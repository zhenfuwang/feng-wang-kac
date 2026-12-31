import FengWangKac.BoltzmannBackwardWindow

/-! # A growing peak must touch a short affine barrier from below -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Backward
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity Partial Partial.Smoothing
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Appendix Relaxation
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}

open Partial.Peaks

theorem first_zero {H : ℝ → ℝ} (hc : ContinuousOn H (Icc s t)) (hs : H s < 0)
    (ht : 0 ≤ H t) (hst : s ≤ t) :
    ∃ r ∈ Ioc s t, H r = 0 ∧ ∀ x ∈ Ico s r, H x < 0 := by
  let Z := Icc s t ∩ H ⁻¹' ({0} : Set ℝ)
  have hk : IsCompact Z := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc hst hc
    (show (0:ℝ) ∈ Icc (H s) (H t) from ⟨hs.le,ht⟩)
  obtain ⟨r,hr,hm⟩ := hk.exists_isMinOn (show Z.Nonempty from ⟨y,hy,he⟩)
    continuous_id.continuousOn
  have hh : H r = 0 := hr.2
  have hr' := lt_of_le_of_ne hr.1.1 (fun h => hs.ne (h.symm ▸ hh))
  refine ⟨r,⟨hr',hr.1.2⟩,hh,fun x hx => ?_⟩
  by_contra! h
  have hx' := hx.2.le.trans hr.1.2
  obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc hx.1 (hc.mono (Icc_subset_Icc_right hx'))
    (show (0:ℝ) ∈ Icc (H s) (H x) from ⟨hs.le,h⟩)
  exact hx.2.not_ge ((show r ≤ z from hm (show z ∈ Z from
    ⟨⟨hz.1,hz.2.trans hx'⟩,hz'⟩)).trans hz.2)

theorem left_slope {g : ℝ → ℝ} (hs : 0 ≤ s) (ht : t ∈ Ioc s τ)
    (hd : HasDerivWithinAt g d (Icc 0 τ) t) (hm : ∀ r ∈ Ico s t, g r < g t) : 0 ≤ d := by
  have hst : Ico s t ⊆ Icc 0 τ := fun _ h => ⟨hs.trans h.1,h.2.le.trans ht.2⟩
  have hh := (hasDerivWithinAt_iff_tendsto_slope' (show t ∉ Ico s t by simp)).mp (hd.mono hst)
  rw [nhdsWithin_Ico_eq_nhdsLT ht.1] at hh
  apply ge_of_tendsto hh
  filter_upwards [Ico_mem_nhdsLT ht.1] with r hr
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm r hr).le) (sub_nonpos.mpr hr.2.le)

theorem contact (hu : LogSolution b γ u τ c C a A L) (hb : b.Folded) (hγ : VerySoft γ)
    (hs : s ∈ Icc 0 τ) (hK : 0 < K) (hM : 0 < M) (hτ : 4*K*(τ-s) ≤ 1)
    (h₀ : ∀ w, u s w ≤ M) (ht : 4*M ≤ u τ v) :
    ∃ t ∈ Ioc s τ, ∃ w, (∀ y, u t y ≤ u t w) ∧ M ≤ u t w ∧ u t w ≤ 3*M ∧
      K*u t w < softQ b γ (u t) w := by
  let H := fun x => height (u x) - (2*M + 4*K*M*(x-s))
  have hc : ContinuousOn H (Icc s τ) :=
    ((height_continuous hu hb hγ).mono (Icc_subset_Icc_left hs.1)).sub (by fun_prop)
  have h₁ : H s < 0 := by
    have hx : height (u s) ≤ M := ciSup_le h₀
    unfold H
    linarith
  have h₂ : 0 ≤ H τ := by
    have hx := ht.trans (dominates (hu.slice _ (right_mem_Icc.mpr hu.time)) _)
    unfold H
    linarith only [hx,hM,mul_le_mul_of_nonneg_right hτ hM.le]
  obtain ⟨t,ht',he,hh⟩ := first_zero hc h₁ h₂ hs.2
  have ht₀ : t ∈ Icc 0 τ := ⟨hs.1.trans ht'.1.le,ht'.2⟩
  obtain ⟨w,hw⟩ := maximum (hu.slice t ht₀)
  unfold H at he hh
  rw [hw] at he
  have hi : u t w ≤ 3*M := by
    linarith only [he,mul_le_mul_of_nonneg_right hτ hM.le,
      mul_le_mul_of_nonneg_left ht'.2 (by positivity : 0 ≤ 4*K*M)]
  refine ⟨t,ht',w,fun y => (dominates (hu.slice _ ht₀) y).trans_eq hw,?_,hi,?_⟩
  · linarith only [hM,he,mul_pos (by positivity : 0 < 4*K*M) (sub_pos.mpr ht'.1)]
  have hd : HasDerivAt (fun x => 2*M + 4*K*M*(x-s)) (4*K*M) t := by
    simpa using (((hasDerivAt_id' t).sub_const s).const_mul (4*K*M)).const_add (2*M)
  have hp := left_slope hs.1 ht' ((time_within hu hb hγ ht₀ w).sub hd.hasDerivWithinAt)
    (fun x hx => by
      simp only [Pi.sub_apply,he]
      exact (sub_le_sub_right (dominates
        (hu.slice x ⟨hs.1.trans hx.1,hx.2.le.trans ht'.2⟩) w) _).trans_lt (hh x hx))
  linarith only [hp,mul_le_mul_of_nonneg_left hi hK.le,mul_pos hK hM]

end Continuation.Backward
end FengWangKac.Boltzmann
