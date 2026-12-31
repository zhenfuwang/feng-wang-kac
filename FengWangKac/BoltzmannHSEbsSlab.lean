import FengWangKac.BoltzmannHSEbrFar

/-! # Averaging one translated velocity against a slab -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}


namespace Interior


namespace Bootstrap

variable {j j₀ : Direction → ℝ}

open scoped Classical
theorem Stock.increment_expected (hs : Stock f ν₀ X B P M δ) (hh : ‖h‖ ≤ r) :
    Expected volume (increment f h) (r*M) := by
  refine ⟨(hs.basic.integrable.sub (hs.basic.integrable.comp_add_right h)).abs,?_⟩
  have he := hs.variation (-h)
  simp only [sub_neg_eq_add,norm_neg] at he
  simpa only [increment,abs_sub_comm (f _) (f _)] using
    he.trans (mul_le_mul_of_nonneg_right hh hs.nn)

theorem Stock.reverse_expected (hs : Stock f ν₀ X B P M δ)
    (hr : 0 < r) (x v : Velocity) :
    Expected volume (fun w => f w * reverseWeight x v w r)
      (√r + 16*(B*(16*√r))) := by
  have hm : MeasurableSet (outside x v r) := slab_meas _ _ _
  have hi : Expected volume f 1 := ⟨hs.basic.integrable,hs.basic.mass.le⟩
  have hj := (hi.scale (Real.sqrt_nonneg r)).add ((indicator_price hs.basic hm 16).trans
    (mul_le_mul_of_nonneg_left (hs.flat _ _ _ (by positivity)) (by norm_num)))
  rw [mul_one] at hj
  simp only [reverseWeight,mul_add,mul_comm (f _) (√r)]
  exact hj

theorem shifted_slab (hs : Stock f ν₀ X B P M δ)
    (hr : 0 < r) (x w h : Velocity) :
    Expected volume (fun v => f (v+h) * directWeight x v w r)
      (16*(B*(16*r))) := by
  let E := slab (x+h) (incoming (x,w)) (16*r)
  have hm : MeasurableSet E := slab_meas _ _ _
  have hi := ((indicator_price hs.basic hm 16).trans
    (mul_le_mul_of_nonneg_left (hs.flat _ _ _ (by positivity)) (by norm_num)))
  let F := fun y => f y * E.indicator (fun _ => (16:ℝ)) y
  have ht : Expected volume F (16*(B*(16*r))) := hi
  have he : (fun v => f (v+h) * directWeight x v w r) = (fun v => F (v+h)) := by
    funext v
    have hu : v ∈ sheet x w r ↔ v+h ∈ E := by simp [E,sheet,slab]
    simp only [F,directWeight,indicator,hu]
  rw [he]
  exact ⟨ht.integrable.comp_add_right _,(integral_add_right_eq_self F h).trans_le ht.le⟩

end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
