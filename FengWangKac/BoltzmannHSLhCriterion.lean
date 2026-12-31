import FengWangKac.BoltzmannHSLhScale

/-! # Supercritical continuation from clipped diagonal Hessian moments -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.Clipped
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

open Appendix.ClassicalUpgrade Higher
variable {i j : Fin 3} {ξ η₀ : Velocity} {Λ α η₁ κ n₀ : ℝ}
variable {u : ℝ → Velocity → ℝ}
variable {v₀ v w x y z X Y Z U D' : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ}
variable {q p : ℝ} {b : Angular} {W : Pair → ℝ} {S : Shell}


open Continuation

/-- Uniform clipped Hessian powers on a fixed horizon give the required
local mass bound, at every center and with an arbitrarily small constant. -/
theorem Uniform.dispersed (hh : Uniform b γ f T p)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hp : 1 < p) (hu : 2*p < 3) (ha : κ < 2*p) (he : 0 < ε) :
    Morrey.Dispersed b γ κ f T ε := by
  let δ := (2*p-κ)/2
  have hδ : 0 < δ := by unfold δ; linarith
  obtain ⟨n,hn⟩ := exists_nat_gt ((κ+δ)/δ)
  have hz : κ+δ ≤ δ*n := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hδ).mp hn).le
  let j := 3*n+2
  have hj : 2*(j+1) = 6*(n+1) := by unfold j; omega
  obtain ⟨K,hK⟩ := hh
  let B := 2^(6*(n+1)) * Continuation.cap b γ f T j
  obtain ⟨r₀,hr,h₁,h₀⟩ := small_factor hδ he (factor p * |K| + |B|)
  refine ⟨r₀,0,hr,?_⟩
  intro τ c C a A L u hT h0 hu' t ht v _ _ _ s hs hs'
  have hs₁ := hs'.trans h₁
  have hv := bracket_pos v
  have hf := hu'.slice t ht
  have hm := mass_bound hf hp hu (hK hT h0 hu' t ht) hs v
  have hM := Continuation.moments hu' hb hγ hg hd hT j t ht
  rw [h0,hj] at hM
  have ht' := (mass_tail hf hs₁ (show 0 < 6*(n+1) by omega) v).trans
    (mul_le_mul_of_nonneg_left hM (by positivity))
  rw [pow_mul] at ht'
  have hm' : 0 ≤ Morrey.mass v s (u t) :=
    integral_nonneg (Morrey.local_nonneg hf.density v s)
  have hw := factor_pos hu
  have h₃ : Morrey.mass v s (u t) ≤ factor p * |K| * s^(κ+δ+δ) := by
    rw [show κ+δ+δ = 2*p by unfold δ; ring]
    exact hm.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_abs_self _) hw.le) (by positivity))
  have hx := interpolate hz ⟨hs,hs₁⟩ (pow_pos hv 6) hm'
    (mul_nonneg hw.le (abs_nonneg K)) (abs_nonneg B) h₃ (ht'.trans (le_abs_self B))
  rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos hv 6),mul_comm _ (bracket v ^ 6)]
  exact hx.trans (mul_le_mul_of_nonneg_right (h₀ s ⟨hs,hs'⟩) (by positivity))

/-- The exponent may depend on the finite horizon. No velocity weight
is needed in the hypothesis on the negative diagonal Hessian entries. -/
theorem rates (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hg : SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hs : γ + ν₀ < -2)
    (hh : ∀ T > (0:ℝ), ∃ p : ℝ, -(γ+ν₀) < 2*p ∧ 2*p < 3 ∧ Uniform b γ f T p) :
    ∃ u, Conclusions b γ f C a L u (particles hf.slice hb.folded hγ) := by
  obtain ⟨ε,he,h⟩ := Morrey.rates hf hb hγ hg hd hs
  apply h
  intro T hT
  obtain ⟨p,hp,hu,hh'⟩ := hh T hT
  exact hh'.dispersed hb hγ hg hd (by linarith) hu hp he

end Fisher.Clipped
end FengWangKac.Boltzmann
