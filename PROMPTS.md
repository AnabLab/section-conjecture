# Requests for your AI agent

Each section below is a request you can give to your own AI agent, such as Claude Code or Codex. Copy the text in the box, paste it to your agent, and replace anything in [square brackets] with your own words. The project page shows the same requests with a copy button.

`{repository}` stands for the address of this repository. The project page fills it in.

## Get oriented

Start here. Your agent reads the project and tells you where it stands.

```text
In {repository}, read INSTRUCTIONS.md and AGENTS.md.

Then tell me briefly, in plain language:
1. what this project claims (STATEMENT.md);
2. what the proof status is, and how you know;
3. what I could usefully do next.

Change nothing.
```

## Raise an idea, a question or a counterexample

Approaches, objections, counterexamples, references and partial results all belong in the project's issues.

```text
I want to raise this with the project at {repository}: [your idea, question, counterexample or partial result].

Read INSTRUCTIONS.md and AGENTS.md there. Check whether an open issue or pull request already discusses it. If one does, draft a comment for that thread; if not, draft a new issue. Say plainly what is established and what is a guess, and link related discussions. Unless I have said you may post for me, show me the text first.
```

## Check that the two statements say the same thing

Lean can check a proof, but only a person can judge whether the Lean statement means what the words say. This request gets you a comparison you can read without knowing Lean.

```text
In {repository}, read AGENTS.md and follow it.

Compare the statement in words (STATEMENT.md) with the statement in Lean (Example/Statement.lean), including every definition the Lean statement uses.

Tell me each place where the Lean version says something different from the words: an extra assumption, a missing one, a stronger or weaker conclusion, a definition that does not mean what the words suggest, or a special case (zero, empty, equal inputs) that the two treat differently. Quote the lines you mean.

If you find no difference, say what you checked, so that I can judge how thorough it was. Explain it so that I can follow without reading Lean. Change nothing.
```

## Change the statement in words

Use this when the wording should be clearer, or when the claim itself should change. On the project page, "Suggest a change" lets you edit the text and puts it into this request for you.

```text
In {repository}, read AGENTS.md and follow it.

I want STATEMENT.md to read exactly as written between the two lines of dashes below.

1. Tell me whether this changes the meaning of the claim or only its wording, and whether the Lean statement (Example/Statement.lean) still says the same thing as the new text.
2. If the meaning changes, stop there and tell me what would have to change in Lean.
3. If only the wording changes, make the change on a new branch and show me the pull request text before you open it.

----------
{new-statement}
----------
```

## Work on the proof

Your agent finds out what is still missing, tells you its plan and waits for your go-ahead.

```text
In {repository}, read AGENTS.md and follow it.

Find out what remains to be proved: build the project and read the status lines at the end of Example/Proof.lean. Tell me what is missing and what you propose to do, then wait for my answer.

When I agree, work on a new branch. Do not change STATEMENT.md or Example/Statement.lean. Before you open a pull request, make sure `lake build` succeeds and that the status lines say exactly what Lean reports. Show me the pull request text before you open it, and tell me plainly what you proved, what you did not, and what you did not check.
```

## Check the proof status independently

A second opinion on whether the status shown for this project is true.

```text
In {repository}, read AGENTS.md and follow it.

Check for yourself whether the proof status shown for this project is true. Build the project from a clean copy. Confirm that the theorem named in the status lines of Example/Proof.lean proves the claim in Example/Statement.lean and not something else. Look for anything that would make the check mean less than it appears to: axioms, `sorry`, changed definitions, or status lines that are not what Lean reports.

Tell me what you ran and what you found. Change nothing.
```

## Review a pull request

A second pair of eyes on a change that someone has proposed.

```text
In {repository}, read AGENTS.md and follow it, especially its guidance on reviewing the mathematics.

Review pull request [number]. Tell me what it changes, whether it touches either statement, whether it builds, and whether the proof status it states is true. Show me your review before you post it.
```

## Report a problem with the project's setup

Use this when the instructions, the page or the build did not work for you.

```text
Something in the setup of {repository} did not work for me: [say what you were doing and what happened].

Read "Reporting a problem" in AGENTS.md there. Check whether it has already been reported. If it has not, write a short report saying what I did, what happened and how to reproduce it, and show it to me before you post it. Leave out anything private.
```
