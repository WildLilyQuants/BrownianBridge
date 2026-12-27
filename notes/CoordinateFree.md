# Notes on our travails with a coordinate-free proof

These comments are relevant to the governance of AI-written code,
so are worth recording.

## User's query to Claude

> How do you, as an LLM, understand coordinate-free proofs? A lot of math/probability/statistics texts out 
there aren't coordinate-free, so does that “contaminate” your training data? 
>
> I myself had found a systematic explanation, for the linear models used in statistics, over finite dimensions,
> only a few years ago, from Wichura's book,
> [*The Coordinate-Free Approach to Linear Models*](https://www.cambridge.org/core/books/coordinatefree-approach-to-linear-models/7FCB9D477143D2DED8D3AAC4CD1184A8).
> Until then, I basically had to extract out the coordinate-free way of doing/explaining things on my own over the years.

## Claude's reply

I can't directly observe how I represent mathematics internally, so I can only answer from how I behave, 
and this project is a fairly clean example.

**Yes, the bias shows, and it showed here.** The first version of Layer 4 was mine:
- it used one type, `Vec ι`, for both sample points and coefficient vectors;
- it used `⬝ᵥ` for both the pairing and the covariance;
- it explained the distinction in comments rather than enforcing it.

When you asked about dual spaces, I predicted that separating them wouldn't pay for a proof this size, 
because of extra conversions and extra `simp` lemmas. That prediction was wrong. The dual version came
out no longer, and parts of it got simpler. My guess is that this reflects what I've read most.
Statistics and probability texts, and especially code, mostly write `cᵀξ` and covariance matrices.
Many also use one symbol for the pairing and the inner product without remarking on it, which is the
habit you pointed out in our original comments. So my default first draft tends to look like the
majority of that writing.

**But "contamination" may not be the right picture.** Coordinate-free writing is also well represented:
- linear algebra in the Halmos tradition;
- functional analysis and differential geometry;
- Mathlib itself, which is coordinate-free by design.

Often both styles exist for the same theorem, which works a bit like a parallel text in two languages: 
it shows how the forms correspond. What's rare is the thing Wichura's book supplies, an explicit and 
systematic account of *which* form is which and why it matters. That's the part you had to work out
yourself over years. I suspect I have the two styles side by side without that discipline being
applied by default. I apply it when asked, or when something forces it.

**Here, Lean was what forced it.** The good design didn't really come from my intuition. When I read
Mathlib's Gaussian library, everything was already stated against the dual: `IsGaussian` by testing
with functionals, and `covarianceBilinDual` as a form on `StrongDual`. Once the types separated
ⓐ from ⓑ, `B` had to become an explicit argument. After that, the type checker kept the roles apart,
and I didn't have to keep track of them. Several of the improvements after that came from your
questions, not from me:
- `stdNoise` as a special case of `drawNoise`;
- dropping the Gaussian hypotheses;
- the dual-basis explanation.

That fits your point about names†. Giving `B` a name made the interface between the two halves 
visible, and once it was visible, the unnecessary hypotheses were easy to spot.

So my honest answer is that I can work in either style. My unprompted habits lean towards the more
common one. The precise reasons for the coordinate-free version tend to come out when a type system,
or a reader who has worked through Wichura, asks for them.

## Footnote on “names”

† In reference to the user's comment that humans often seem not to grasp concepts well unless
explicit names are given for them, also known as the Whorfian hypothesis:

* “*Language shapes the way we think, and determines what we can think about.*” — Benjamin Lee Whorf
* “*The connection between the language in which we think/program and the problems and solutions we can imagine is very close. For this reason restricting language features with the intent of eliminating programmer errors is at best dangerous.*” — Bjarne Stroustrup, The C++ Programming Language, Special Edition (2000).
* “*If something is a well-specified action, separate it out from its surrounding code and give it a name.*” — C++ Core Guidelines
* “*A powerful programming language is more than just a means for instructing a computer to perform tasks. The language also serves as a framework within which we organize our ideas about processes.*” — Abelson and Sussman, Structure and Interpretation of Computer Programs

Note though, that modern cognitive science rejects the strong Whorfian claim that language strictly determines or blocks thought.
Pre-verbal infants as young as 3 months already detect abstract same–different relations without words. What researchers do find is stronger and more useful for software engineering: naming doesn't create the capacity to think — it makes fragile, relational ideas cheaper to hold, easier to retrieve, and more stable to reason over.

## Additional background

- I (the user) generally prefer coordinate-free proofs.
  - I also prefer “type checks” in my own math.  In my own hand-written work, when working with multiple vector
    spaces at the same time, their inner products often get subscripts.
  - I prodded Claude near the end to make one despite its initial reservations.
  - Earlier in the session I had accepted Claude's hint that a coordinate-free proof was not worth 
    doing given this project's size.
  - At the time, Claude thought that introducing more type-based abstractions would bloat the proof
    severely, because when we created our own `def` for the unit vector, we needed to state
    ‘obvious’ lemmas for facts that Lean could not unravel on its own.
  - It turned out Mathlib already had many of those abstractions we needed, so Claude's original
    concern did not play out.
- The topic had come up while I was trying to understand Claude's original ‘coordinateful’ proof, 
  which did still split off the algebra from the probabilistic considerations.
  - I had remarked early on that Claude's clever approach had some points in common with Wichura's approach.
  - And then it turned out that the algebraic calculations were on *coefficient vectors*, which I immediately
    recognized as elements of some dual space.
  - One key turning point was when I asked Claude if the proofs for Layer 2 and 3, which had been written
    for scalars, could be written for an abstract vector space `V`, so that Layer 4 does not have to repeat
    the definitions and theorems for the coefficient vectors.  Claude did not take that initiative on its
    own, but agreed with my suggestion with no reservation.
- For me to understand the proof, I ended up annotating the definitions, with Claude's help.
  - In particular, we drafted long comments on the different roles ⓐ and ⓑ taken by the vectors of `Vec ι`,
    and the different interpretations of the dot product `⬝ᵥ`.
  - This process took several hours, with some false starts on my end.
  - So afterwards I wondered if there were less clumsy ways that would scale to bigger proofs.
- There was an inkling of coordinate freedom in Claude's work at the beginning.
  - Claude created Layer 1, which uses linear forms internally, even before we started the proofs in Lean.
  - And Layer 1 was the inspiration for me to write down the alternate formulation in the algorithm in [notes/InitialProposal.md](my design/proposal), that treated the increments more abstractly and separated out their effects. 
  - At the very beginning, there was only the first and original formulation, as a stack machine.
    If I did not supply the alternate formulation to Claude, then Claude might have come up with one
    on its own, perhaps with greater difficulty.
