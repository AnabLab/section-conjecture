# Results

Results contributed along the way: reductions, lemmas, examples, comparisons of definitions, arguments and observations. Each result has its own page, written in a Markdown file in `pages/results/`. Its words say what it is and how far it has been checked, and link to any supporting files.

- [Restriction to the constants factors through the étale quotient](pages/results/structure-map.md)

To add a result, write a Markdown file in `pages/results/`, list it in [pages.toml](pages.toml) under the path `results`, and add a line for it above. Words alone are enough. A Lean file goes in `SectionConjecture/`, where every build compiles it and checks the status lines at its end. An argument still under discussion can also start as an issue.
