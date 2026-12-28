import FengWangKac.LandauCutFar

/-! # Interior matrix estimates uniform in the observation radius -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {S : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Cut

open Walk
variable {seq : ℕ → Velocity → ℝ} {φ : ℕ → ℕ} {ι : Type*} [Fintype ι]

theorem interior_entry (n : ℕ) (ha : 0 < A) (hb : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃ε R r f⦄, 0 < ε → 0 < R → 1 ≤ r → Supported f R →
      ContDiff ℝ ∞ f → Bounded f B → LocalDecay (4*r) n 3 A f →
      ∀ i j, ∀ I : Word, I.length ≤ n+1 → ∀ x, ‖x‖ ≤ r →
        |partialD I (entry ε f i j) x| ≤ C := by
  obtain ⟨K,hK,hk⟩ := cut_decay ha n
  obtain ⟨L,hL,hl⟩ := higher_entry hK
  obtain ⟨M,hM,hm⟩ := far_uniform hb (n+1)
  refine ⟨L+M,by positivity,?_⟩
  intro ε R r f he hR hr hs hf hf' hd i j I hi x hx
  have h₁ : 1 ≤ 2*r := by linarith
  have h₂ : Decay n 3 K (inside r f) :=
    hk h₁ hf (by rwa [show 2*(2*r) = 4*r by ring])
  rw [split_entry he hR hs hf r]
  exact (abs_add_le _ _).trans (add_le_add
    (hl he hR (supported_inside hs r) (smooth_inside hf r) h₂ i j I hi x)
    (hm ε he i j I hi hf' hr hx))

end Cut

end Landau

end FengWangKac
