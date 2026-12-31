import FengWangKac.BoltzmannHSUgStable

/-! # Time Taylor estimates in every weighted spatial difference -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade.HigherOrder.Spacetime
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {h α μ σ : ℝ}

open Decay
open Third
variable {n k j i : ℕ} {d : ℕ} {X₀ : Frame} {u₀ : Velocity}
variable {xs ys zs : List Velocity}

variable {u' w₁ w₂ : ℝ → Velocity → ℝ} {f₁ f₂ g₁ g₂ : Velocity → ℝ}
variable {L₁ L₂ M₁ M₂ : ℝ} {I : Set ℝ}
theorem Evolves.add (h : Evolves I u u') (g : Evolves I w₁ w₂) :
    Evolves I (u+w₁) (u'+w₂) :=
  fun t ht v => (h t ht v).add (g t ht v)

theorem Evolves.difference (h : Evolves I u u') (xs : List Velocity)
    (ht : t ∈ I) (v : Velocity) :
    HasDerivWithinAt (fun r => branch xs (u r) v) (branch xs (u' t) v) I t := by
  induction xs generalizing v with
  | nil => exact h t ht v
  | cons x xs ih => exact (ih (v+x)).sub (ih v)

theorem Evolves.variation (h : Evolves I u u') (hi : Convex ℝ I) (g : Uniform I u') :
    Lipschitz I u := by
  intro k d
  obtain ⟨M,hM,hm⟩ := g k d
  refine ⟨M,hM,fun s hs t ht => ?_⟩
  intro xs hw hn v
  have hv (r) (hr : r ∈ I) := hm r hr hw hn v
  simp only [← Real.norm_eq_abs] at hv
  rw [branch_minus,Pi.sub_apply,← Real.norm_eq_abs]
  exact (hi.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r hr => h.difference xs hr v) hv hs ht).trans_eq (by rw [Real.norm_eq_abs]; ring)

def remainder (u u' : ℝ → Velocity → ℝ) (s t : ℝ) :=
  u t - u s - (t-s) • u' s

theorem branch_remainder (u u' : ℝ → Velocity → ℝ) (s t : ℝ) (xs : List Velocity)
    (v : Velocity) :
    branch xs (remainder u u' s t) v =
      branch xs (u t) v - branch xs (u s) v - (t-s) * branch xs (u' s) v := by
  rw [remainder,branch_minus,branch_minus,Pi.sub_apply,Pi.sub_apply]
  change _ - branch xs (fun v => (t-s)*u' s v) v = _
  rw [branch_scale]

theorem Evolves.taylor (h : Evolves I u u') (hi : Convex ℝ I)
    (g : Lipschitz I u') (k d : ℕ) :
    ∃ M ≥ 0, ∀ s ∈ I, ∀ t ∈ I, Shape k d (M * |t-s|^2) (remainder u u' s t) := by
  obtain ⟨M,hM,hm⟩ := g k d
  refine ⟨M,hM,fun s hs t ht => ?_⟩
  intro xs hw hn v
  have hsub := hi.ordConnected.uIcc_subset hs ht
  let F := fun r => branch xs (u r) v - (r-s)*branch xs (u' s) v
  have hd (r) (hr : r ∈ uIcc s t) : HasDerivWithinAt F
      (branch xs (u' r) v - branch xs (u' s) v) (uIcc s t) r := by
    have he := ((hasDerivAt_id' r).sub_const s).mul_const (branch xs (u' s) v)
    rw [one_mul] at he
    exact ((h.difference xs (hsub hr) v).mono hsub).sub he.hasDerivWithinAt
  have hv (r) (hr : r ∈ uIcc s t) :
      ‖branch xs (u' r) v - branch xs (u' s) v‖ ≤ M * |t-s| * factor xs * tail k v := by
    have hl := hm s hs r (hsub hr) hw hn v
    rw [branch_minus,Pi.sub_apply] at hl
    rw [Real.norm_eq_abs]
    have hr' : |r-s| ≤ |t-s| := by
      rw [← Real.dist_eq,← Real.dist_eq,dist_comm t s]
      exact Real.dist_le_of_mem_uIcc hr left_mem_uIcc
    have hp := factor_nonneg xs
    have ht' := tail_pos k v
    exact hl.trans (by gcongr)
  have hh := (convex_uIcc s t).norm_image_sub_le_of_norm_hasDerivWithin_le hd hv
    left_mem_uIcc right_mem_uIcc
  simp only [Real.norm_eq_abs,F,sub_self,zero_mul,sub_zero] at hh
  rw [branch_remainder,sub_right_comm]
  exact hh.trans_eq (by ring)

end Appendix.ClassicalUpgrade.HigherOrder.Spacetime
end FengWangKac.Boltzmann
