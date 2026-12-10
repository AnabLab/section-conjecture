# Requests for your agent

## Start with my agent

```text
Read and follow AGENTS.md in {repository}. If this is my first visit with an agent, help me get oriented and set up for what I want to do. Use what you already know about me. If I have already done or skipped onboarding here, continue with my request. If I have no particular task in mind, suggest one place to start.
```

## Explore a research direction

```text
Read INSTRUCTIONS.md, AGENTS.md and STATEMENT.md in {repository}. I am interested in [area or idea]. Read the relevant GitHub issues and PRs, including their newest comments. Identify a precise question we could work on and which conjecture it would advance. Tell me what is known, what we would need to show, and one possible obstruction. Give me links to the sources you checked.
```

## Compare the words and the formalization

```text
In {repository}, follow AGENTS.md and compare STATEMENT.md with SectionConjecture/Statements.lean and Bresciani's two conjectures in §1. Trace the definition of the base field, the two groups of sections, hyperbolicity, the order of the quantifiers and the conclusion at a boundary point. Tell me where you found each condition, and which geometric identifications are explained on paper or proved in Lean. Suggest a correction if something differs.
```

## Develop or challenge an approach

```text
Read issue [number] in {repository}, its linked work, and AGENTS.md. Work on [specific argument or subproblem]. Try a boundary case and compare the hypotheses with the result being cited. Draft a comment with a proof, a counterexample, or the first step that remains unresolved; make its exact scope clear.
```

## Contribute a formal lemma

```text
Read AGENTS.md in {repository}. Formalize [lemma] in SectionConjecture/, reusing definitions where they fit. Compare the Lean type with the intended claim and run lake build. Report what follows, what assumptions remain, and how this helps a target. Prepare a focused pull request if I have authorized you to publish.
```

## Improve this page or the instructions

```text
Read INSTRUCTIONS.md and AGENTS.md in {repository}. I want to change [passage, Lean declaration, copyable prompt, or page behavior]. Find the source the page actually displays, propose the smallest clear edit, and check the result. If this changes the mathematical meaning, explain the difference and check the matching Lean or prose.
```

## Propose revised wording for a statement

```text
Read INSTRUCTIONS.md, AGENTS.md and STATEMENT.md in {repository}. Here is my proposed wording:

{new-statement}

Compare it with the current text, the corresponding Lean declarations in SectionConjecture/Statements.lean and the definitions they use. Tell me whether it changes the mathematical meaning. Prepare the appropriate prose and Lean edits together for review.
```

## Hand off an unfinished approach

```text
In {repository}, follow AGENTS.md. Help me hand off [argument or issue]. Write down the strongest claim we can justify, its hypotheses, the first step still open and a test that might settle it. Link related work and credit its authors. Draft a comment that another contributor could pick up.
```

## Try an independent derivation

```text
In {repository}, follow AGENTS.md. Starting with only this lemma and its hypotheses, try to derive it or find an obstruction: [statement and hypotheses]. Record your reasoning before reading the proposed proof or its reviews. Then compare the arguments and tell me where they agree or diverge.
```
