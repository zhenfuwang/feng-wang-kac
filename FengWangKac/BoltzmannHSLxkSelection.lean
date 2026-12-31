import FengWangKac.BoltzmannHSLxkBound

/-! # A deterministic selection principle for finite projected distributions -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Transport
open MeasureTheory
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type} {Ω : Type} [MeasurableSpace Ω]
variable {K L M T R C D ε η δ r s t u : ℝ} {y z v w : E}

variable {a : ℝ → H} {A : Coordinates H E}

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable {m : Measure E} [m.IsAddHaarMeasure]

variable {P : Game A} {q : Localizer m r}

variable [Nonempty H] (X : Cloud A Ω P.T C)
variable (hq : ∀ s ∈ Icc 0 P.T, X.Evolves (q.avg (P.value s)))

/-- Duality between the projected distributional equation and deterministic
controls. A single family of smooth cylinder tests suffices. -/
theorem Cloud.control_bound (h0 : ∀ᵐ ω ∂X.μ 0, X.Y 0 ω = y)
    (m : Measure E) [m.IsAddHaarMeasure]
    (he : ∀ r, 0 < r → ∃ q : Localizer m r,
      ∀ F, Continuous F → X.Evolves (q.avg F)) :
    X.test P.G P.T ≤ P.value 0 y + P.η * (P.T*C) := by
  have hh (r : ℝ) (hr : 0 < r) :
      X.test P.G P.T ≤ P.value 0 y + 2*P.lip*r + P.T*(P.M*r+P.η*C) := by
    obtain ⟨q,hq⟩ := he r hr
    exact X.approximate (q := q) (fun s hs => hq _ (P.value_cont hs)) h0
  have hc : Continuous (fun r => P.value 0 y + 2*P.lip*r + P.T*(P.M*r+P.η*C)) :=
    by fun_prop
  have hh' := ge_of_tendsto (hc.continuousWithinAt (x := 0) (s := Ioi 0))
    (show ∀ᶠ r in 𝓝[>] (0:ℝ), X.test P.G P.T ≤
      P.value 0 y + 2*P.lip*r + P.T*(P.M*r+P.η*C)
      from mem_of_superset self_mem_nhdsWithin fun _ h => hh _ h)
  linarith

/-- A positive ensemble reward beyond the mean budget produces a step
control with positive net reward. The control lives on the original
space of one-particle laws, before projection. -/
theorem Cloud.select (h0 : ∀ᵐ ω ∂X.μ 0, X.Y 0 ω = y)
    (m : Measure E) [m.IsAddHaarMeasure]
    (he : ∀ r, 0 < r → ∃ q : Localizer m r,
      ∀ F, Continuous F → X.Evolves (q.avg F))
    (hp : K + P.η * (P.T*C) < X.test P.G P.T) :
    ∃ a, Steps a ∧ K < P.pay 0 y a := by
  have hh := X.control_bound h0 m he
  by_contra! hn
  exact (not_le_of_gt hp) (hh.trans (add_le_add (P.value_le _ _ hn) le_rfl))

end Transport
end FengWangKac.Boltzmann
