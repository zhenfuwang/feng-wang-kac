import FengWangKac.LandauHigherInitial
import FengWangKac.LandauReference

/-! # Proposition 2.6 and Lemmas 2.7 and 2.8 for the constructed flow -/

noncomputable section
open Real Set
open scoped ContDiff

namespace FengWangKac.Landau
open Ordered Bernstein HigherDiffusion

/-- The three estimates start from the same finite list of logarithmic
derivatives. There is no additional assumption on the positive-time flow. -/
theorem higher_from_initial (a : InitialBounds) (m : ℕ) (hm : 0 < m) (L : ℕ → ℝ) :
    ∃ A > (0:ℝ), ∃ B > (0:ℝ), ∃ C > (0:ℝ),
    ∀ {p : Velocity → ℝ} (hp : InitialDensity a p), Jets m (logDensity p) →
      (∀ k, 0 < k → k ≤ m → ∀ v, logDerivativeNorm k p v ≤ L k * bracket v ^ k) →
      let u := flow hp
      (∀ t, 0 ≤ t → ∀ k, 0 < k → k ≤ m → ∀ v,
        logDerivativeNorm k (u t) v ≤ A * bracket v ^ k ∧
        landauDerivativeNorm k (u t) v ≤ B / bracket v ^ (k+1)) ∧
      ∀ t, 0 < t → ∀ v, landauParabolic u (fun s x => orderedSquare m (u s) x / u s x) t v ≤
        -(landauHigherDissipation m (u t) v / u t v) +
        C * (orderedSquare m (u t) v / u t v / bracket v + bracket v ^ (2*m-1) * u t v) := by
  obtain ⟨A,hA,ha⟩ := higher_logarithmic_estimates_of_initial a m hm L
  obtain ⟨B,hB,hb⟩ := landau_diffusion_estimates a m hm L
  obtain ⟨_,_,C,hC,hc⟩ := landau_higher_estimates a m hm L
  refine ⟨A,hA,B,hB,C,hC,?_⟩
  intro p hp hj h₀
  have hu := reference hp
  have hi := hu.density hp
  have hn := hu.norms hp
  obtain ⟨σ,hσ⟩ := hu.solution.exists_frame
  rw [← hu.initial] at hj h₀
  exact ⟨fun t ht k hk hk' v =>
    ⟨ha _ σ hi hσ hu.smooth hn hj h₀ t ht k hk hk' v,
     hb _ hi hu.solution hu.smooth hn hj h₀ t ht k hk hk' v⟩,
    fun t ht => (hc _ hi hu.solution hu.smooth hn hj h₀ t ht).2⟩

end FengWangKac.Landau
