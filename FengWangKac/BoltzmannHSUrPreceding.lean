import FengWangKac.BoltzmannHSUrSlope

/-! # Backward growth at every singular time on bounded time intervals -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Partial.Smoothing
open Appendix Appendix.ClassicalUpgrade.HigherOrder
open Appendix.ClassicalUpgrade.HigherOrder.Spacetime
open Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {h α μ σ : ℝ}

open Decay
variable {n k j i : ℕ} {d : ℕ} {X₀ : Frame} {u₀ : Velocity}
variable {xs ys zs : List Velocity}

variable {u' w₁ w₂ : ℝ → Velocity → ℝ} {f₁ f₂ g₁ g₂ : Velocity → ℝ}
variable {L₁ L₂ M₁ M₂ : ℝ} {I : Set ℝ}
variable {φ : ℕ → ℕ} {S : Viscosity.Scheme b γ f}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {κ Λ : ℝ} {E J₀ : Set ℝ}
variable {γ' : ℝ}
theorem scheme_inverse (S : Scheme b γ f) (hT : 0 ≤ T) (hα : 0 < α) (he : γ+α = -2) :
    ∃ P > (0:ℝ), ∀ n, ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 t, ∀ M : ℝ,
      (∀ w, S.path n s w ≤ M) → ∀ v,
      M^(-α) ≤ S.path n t v^(-α) + P*(t-s) := by
  obtain ⟨P,hP,h⟩ := scheme_slope S hT hα he
  refine ⟨α*(P+1/2),by positivity,fun n t ht s hs M hm v => ?_⟩
  obtain ⟨_,_,_,_,_,hu⟩ := S.regular n t ht.1
  exact inverse_shift hu (S.first_law n).folded (S.kinetic n) hα hP
    (fun _ hx => h n _ (Icc_subset_Icc_right ht.2 hx)) hs hm v

/-- The entire family of approximations has large peaks at every fixed
time sufficiently close on the left to a burst, even if it also lies in
the exceptional set. -/
theorem high_before (S : Scheme b γ f) (φ : ℕ → ℕ) (hT : 0 ≤ T)
    (hα : 0 < α) (he : γ+α = -2) :
    ∃ P > (0:ℝ), ∀ t ∈ Ioc 0 T, Burst (S.path ∘ φ) t → ∀ s ∈ Ico 0 t, ∀ M > (0:ℝ),
      P*(t-s) < M^(-α) → ∀ᶠ n in atTop, ∃ v, M < S.path (φ n) s v := by
  obtain ⟨P,hP,h⟩ := scheme_inverse S (show 0 ≤ T+1 by positivity) hα he
  refine ⟨P,hP,fun t ht hb s hs M hM hm => ?_⟩
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (lt_min (lt_min (sub_pos.mpr hs.2) one_pos)
    (div_pos (sub_pos.mpr hm) hP))
  have hi := hδ'.trans_le (min_le_left _ _)
  have hd := (lt_div_iff₀ hP).mp (hδ'.trans_le (min_le_right _ _))
  obtain ⟨N,hN,h'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((tendsto_rpow_neg_atTop hα).eventually (gt_mem_nhds (show
      0 < M^(-α) - P*(t+δ-s) by linarith only [hd])))).exists
  filter_upwards [hb δ hδ N] with n hn
  obtain ⟨r,hr,v,hv⟩ := hn
  change N < S.path (φ n) r v at hv
  rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hr
  have hs' : s ≤ r := by linarith only [hr.1,hi.trans_le (min_le_left _ _)]
  have ht' : r ≤ T+1 := by linarith only [hr.2,ht.2,hi.trans_le (min_le_right _ _)]
  by_contra! hh
  have ha := h (φ n) r ⟨hs.1.trans hs',ht'⟩ s ⟨hs.1,hs'⟩ M hh v
  have hu := Real.rpow_le_rpow_of_nonpos hN hv.le (neg_nonpos.mpr hα.le)
  linarith only [ha,h',hu,mul_lt_mul_of_pos_left hr.2 hP]

theorem InteriorBounds.before (hi : InteriorBounds S) (H : Balance γ ν₀ σ κ)
    (hb : PowerAngles b β ν₀ (π/2) l D) (h : S.Limit φ u)
    (hT : 0 ≤ T) (hα : 0 < α) (he : γ+α = -2) :
    ∃ P > (0:ℝ), ∀ t ∈ singular u, t ≤ T → ∀ s ∈ smoothTimes u, s < t →
      ∀ M > (0:ℝ), (∀ᵐ v, u s v ≤ M) → M^(-α) ≤ P*(t-s) := by
  obtain ⟨P,hP,hp⟩ := high_before S φ hT hα he
  refine ⟨P,hP,fun t ht ht' s hs hst M hM hm => ?_⟩
  have hz : 0 < s := hs.1
  have hb' : Burst (S.path ∘ φ) t := by rw [singular_eq H hb h] at ht; exact ht.2
  have hc := hi.compact H hb h (isCompact_singleton (x := s)) (singleton_subset_iff.mpr hs)
  have hv := hc.values (fun _ hx => (mem_singleton_iff.mp hx).symm ▸ hz.le) h
  have hcont := (hc.uniform hv).diff (mem_singleton s)
  have hh : ∀ v, version S φ s v ≤ M := continuous_le_of_ae hcont.continuous
    (((version_eq h hz.le).and hm).mono fun _ h' => h'.1.trans_le h'.2)
  by_contra! hn
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (sub_pos.mpr
    ((Real.rpow_lt_rpow_iff_of_neg (Real.rpow_pos_of_pos
      (mul_pos hP (sub_pos.mpr hst)) (-α)⁻¹) hM (neg_neg_of_pos hα)).mp
        (by rwa [Real.rpow_inv_rpow (mul_pos hP (sub_pos.mpr hst)).le (neg_neg_of_pos hα).ne])))
  have hd := (Real.rpow_lt_rpow_iff_of_neg (Real.rpow_pos_of_pos
      (mul_pos hP (sub_pos.mpr hst)) (-α)⁻¹) (add_pos hM hδ) (neg_neg_of_pos hα)).mpr
      (lt_sub_iff_add_lt'.mp hδ')
  rw [Real.rpow_inv_rpow (mul_pos hP (sub_pos.mpr hst)).le (neg_neg_of_pos hα).ne] at hd
  obtain ⟨n,hn,v,h'⟩ := ((hc.strong_version
    (singleton_subset_iff.mpr (right_mem_Icc.mpr hz.le)) h 0 0 δ hδ).and
    (hp t ⟨ht.1,ht'⟩ hb' s ⟨hz.le,hst⟩ (M+δ) (add_pos hM hδ) hd)).exists
  have hl := (hn s (mem_singleton s)).size.bound v
  change |S.path (φ n) s v - version S φ s v| ≤ δ at hl
  linarith only [h',hh v,le_trans (le_abs_self _) hl]

end Continuation.Partial.Smoothing
end FengWangKac.Boltzmann
