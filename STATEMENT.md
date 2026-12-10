# Sums and products of even numbers

*This is the small example that comes with the template. Replace it with your project's statement.*

A natural number $n$ is **even** when $n = 2k$ for some natural number $k$. In Lean this is `IsEven`. The natural numbers start at $0$, so $0$ is even.

## The sum of two even numbers is even

Lean: `SumClaim`

If $m$ and $n$ are even natural numbers, then $m + n$ is even.

## The product of an even number with any number is even

Lean: `ProductClaim`

If $m$ is an even natural number and $n$ is any natural number, then $mn$ is even.

*No proof of this one is recorded here. It is left that way on purpose, to show how a target without a proof appears.*

## Notes

- Nothing is assumed about $m$ and $n$ beyond what is stated. They may be equal.
- A target is a section like the two above: its first line names the Lean declaration that states it.
