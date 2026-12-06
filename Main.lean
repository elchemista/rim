import Rim.Social

open Rim.Social

namespace SocialCLI

inductive Input where
  | edit (cmd : Command)
  | status (viewer peer : UserId)
  | feed (viewer : UserId)
  | read (viewer sequence : Nat)
  | help

def helpText := String.intercalate "\n" [
  "profile ID NAME",
  "follow|unfollow|block|unblock ACTOR PEER",
  "request|unfriend ACTOR PEER",
  "accept|decline|withdraw ACTOR PEER GENERATION",
  "post AUTHOR public|friends TEXT",
  "status VIEWER PEER | feed VIEWER | read VIEWER POST_ID",
  "help | quit"]

def parse (words : List String) : Option Input := do
  match words with
  | ["help"] => return .help
  | "profile" :: who :: name => return .edit (.profile (← who.toNat?) (String.intercalate " " name))
  | "post" :: who :: audience :: body =>
    let scope ← match audience with
      | "public" => some Audience.publicPost | "friends" => some .friendsOnly | _ => none
    return .edit (.publish (← who.toNat?) scope (String.intercalate " " body))
  | ["feed", who] => return .feed (← who.toNat?)
  | ["read", who, seq] => return .read (← who.toNat?) (← seq.toNat?)
  | ["status", who, peer] => return .status (← who.toNat?) (← peer.toNat?)
  | [verb, who, peer] =>
    let op ← match verb with
      | "follow" => some ConnectionAct.follow | "unfollow" => some .unfollow
      | "block" => some .block | "unblock" => some .unblock
      | "request" => some (.friendship .request) | "unfriend" => some (.friendship .unfriend)
      | _ => none
    return .edit (.connect (← who.toNat?) (← peer.toNat?) op)
  | [verb, who, peer, number] =>
    let g ← number.toNat?
    let op ← match verb with
      | "accept" => some (FriendshipAct.accept g) | "decline" => some (.decline g)
      | "withdraw" => some (.withdraw g) | _ => none
    return .edit (.connect (← who.toNat?) (← peer.toNat?) (.friendship op))
  | _ => none

def reasonText : Reason → String
  | .unknownProfile => "unknown profile"
  | .duplicateProfile => "profile ID already exists"
  | .emptyText => "text must contain a non-whitespace character"
  | .sameProfile => "two distinct profiles are required"
  | .blocked => "connection unavailable"
  | .alreadyPending => "a request is already pending"
  | .alreadyFriends => "already friends"
  | .staleRequest => "stale request generation"
  | .wrongRequest => "no matching pending request for this actor"
  | .notFriends => "no active friendship"

def statusText (s : State) (viewer peer : UserId) : String := Id.run do
  if let some e := s.pairError viewer peer then return "error | " ++ reasonText e
  if s.blockedBetween viewer peer then return "connection unavailable"
  let slot := s.bonds (pair viewer peer)
  let description := match slot.phase with
    | .idle => "none"
    | .pending sender recipient => s!"pending #{slot.generation} ({sender} -> {recipient})"
    | .friends => "friends"
  return s!"following={s.following (viewer, peer)} | friendship={description}"

def postText (s : State) (p : Post) : String :=
  let audience := match p.audience with | .publicPost => "public" | .friendsOnly => "friends"
  s!"#{p.sequence} | {(s.profiles p.author).getD "?"} ({p.author}) | {audience} | {p.body}"

def respond (s : State) : Input → State × String
  | .help => (s, helpText)
  | .status viewer peer => (s, statusText s viewer peer)
  | .feed viewer =>
    if (s.profiles viewer).isNone then (s, "error | unknown profile")
    else match s.feed viewer with
      | [] => (s, "(empty feed)")
      | posts => (s, String.intercalate "\n" (posts.map (postText s)))
  | .read viewer seq =>
    (s, ((s.readPost? viewer seq).map (postText s)).getD "post unavailable")
  | .edit cmd =>
    let reply := execute s cmd
    let message := match reply.error with
      | some e => "rejected | " ++ reasonText e
      | none => match cmd with
        | .connect a b (.friendship .request) => s!"requested #{(reply.state.bonds (pair a b)).generation}"
        | .publish .. => s!"published #{reply.state.timeline.posts.length}"
        | _ => "ok"
    (reply.state, message)

def processLine (s : State) (line : String) : State × String :=
  let words := (line.splitToList Char.isWhitespace).filter (fun word => !word.isEmpty)
  match parse words with
  | none => (s, "error | invalid command (type help)")
  | some input => respond s input

def demo : List String := [
  "profile 1 A", "profile 2 B", "follow 1 2",
  "post 2 public First", "post 2 friends Second", "request 1 2", "withdraw 1 2 1",
  "request 1 2", "accept 2 1 1", "status 1 2", "feed 1", "accept 2 1 2", "feed 1"]

def interactive : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  output.putStrLn "Local social model. Type help for commands."
  output.flush
  let mut state : State := {}
  repeat
    let line ← input.getLine
    if line.isEmpty || line.trimAscii == "quit".toSlice then break
    if blank line then continue
    let (next, message) := processLine state line
    state := next
    output.putStrLn message
    output.flush

end SocialCLI

def main (args : List String) : IO UInt32 := do
  match args with
  | [] => SocialCLI.interactive
  | ["--demo"] =>
    let mut state : State := {}
    for line in SocialCLI.demo do
      let (next, message) := SocialCLI.processLine state line
      state := next
      IO.println s!"> {line}\n{message}"
  | ["--help"] => IO.println SocialCLI.helpText
  | _ =>
    IO.eprintln "usage: social [--demo|--help]"
    return 2
  return 0
