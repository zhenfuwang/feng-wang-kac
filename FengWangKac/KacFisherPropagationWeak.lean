import FengWangKac.KacFisherPropagationPolynomial

/-!
# Weak equation of the implicit pair step

The step transports the generator onto any smooth test. Both the
test identity and Fisher contraction use the same compact radial
weight, which can be chosen after solving the equation.
-/

noncomputable section
open MeasureTheory Finset Real
open scoped ContDiff

namespace FengWangKac.KacFisherPropagation
open Rotation

variable {ρ φ g : Velocity → ℝ} {s h : ℝ}

theorem lap_symmetric (hw : Weight ρ) (hφ : ContDiff ℝ ∞ φ) (hg : ContDiff ℝ ∞ g) :
    avg ρ (fun x => φ x * lap g x) = avg ρ (fun x => lap φ x * g x) := by
  have hi (i : Fin 3) := hw.int_mul (hφ.continuous.mul (X_smooth i (X_smooth i hg)).continuous)
  have hj (i : Fin 3) := hw.int_mul ((X_smooth i (X_smooth i hφ)).continuous.mul hg.continuous)
  simp only [avg,lap,sum_mul,mul_sum]
  rw [integral_finset_sum _ (fun i _ => hi i),integral_finset_sum _ (fun i _ => hj i)]
  refine sum_congr rfl fun i _ => ?_
  change avg ρ (fun y => φ y * X i (X i g) y) = avg ρ (fun y => X i (X i φ) y * g y)
  rw [hw.ibp i (X_smooth i hφ) hg,hw.ibp i hφ (X_smooth i hg),neg_neg]

theorem weak_equation (hw : Weight ρ) (hs : 0 < s) (hg : ContDiff ℝ ∞ g)
    (h : ℝ) (hφ : ContDiff ℝ ∞ φ) :
    avg ρ (fun x => φ x * g x) =
      avg ρ (fun x => φ x * resolvent s h g x) +
      h * avg ρ (fun x => rate s x * lap φ x * g x) := by
  have h₁ := hw.int_mul (hφ.continuous.mul hg.continuous)
  have h₂ := (rate_weight hw hs).int_mul (hφ.continuous.mul (lap_smooth hg).continuous)
  have he : (fun x => ρ x * (φ x * resolvent s h g x)) =
      fun x => ρ x * (φ x * g x) - h * (ρ x * rate s x * (φ x * lap g x)) := by
    funext x
    unfold resolvent
    ring
  have he' : (fun x => ρ x * (rate s x * lap φ x * g x)) =
      fun x => ρ x * rate s x * (lap φ x * g x) := by
    funext x
    ring
  have hx := lap_symmetric (rate_weight hw hs) hφ hg
  unfold avg at *
  dsimp only at *
  rw [he,he',integral_sub h₁ (h₂.const_mul _),integral_const_mul,hx,sub_add_cancel]

/-- One weak Euler step in center and relative variables. -/
theorem weak_centered_step {F : Velocity → Velocity → ℝ}
    (hs : 0 < s) (hh : 0 ≤ h) (hf : PolynomialFamily F)
    (hp : ∀ c x, 0 < F c x) (he : ∀ c x, F c (-x) = F c x) :
    ∃ G : Velocity → Velocity → ℝ, ContDiff ℝ ∞ (Function.uncurry G) ∧
      family s h G = F ∧ (∀ c x, 0 < G c x) ∧ (∀ c x, G c (-x) = G c x) ∧
      ∀ c ρ, Weight ρ →
        avg ρ (G c) = avg ρ (F c) ∧
        (avg ρ (externalFisher G c) + avg ρ (fisher (G c)) ≤
          avg ρ (externalFisher F c) + avg ρ (fisher (F c))) ∧
        ∀ φ, ContDiff ℝ ∞ φ →
          avg ρ (fun x => φ x * G c x) =
            avg ρ (fun x => φ x * F c x) + h * avg ρ (fun x => rate s x * lap φ x * G c x) := by
  obtain ⟨G,hG,rfl,hp',he',hcost⟩ := centered_polynomial_step hs hh hf hp he
  refine ⟨G,hG,rfl,hp',he',fun c ρ hw => ?_⟩
  have hg := Commutation.smooth_slice hG c
  exact ⟨(avg_resolvent hw hs hg h).symm,hcost c ρ hw,fun _ hφ => weak_equation hw hs hg h hφ⟩

end FengWangKac.KacFisherPropagation
