import FengWangKac.BoltzmannHSUapAngle

/-! # Cutoff error at low speeds and grazing deflections -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {α q x y z F G r₀ : ℝ}
variable {X : Spin} {P : Spin × Velocity → ℝ} {p : Pair} {e : Event}
variable {Z Φ : ℝ → ℝ}
variable {J : ℝ} {W' : Rate} {E : Event → ℝ}

def tailPrice (b : Angular) (γ κ R : ℝ) :=
  R^(γ-κ)*ClassicalUpgrade.moment b + grazingMoment b R

theorem tailPrice_nn (hb : FirstMoment b) (γ κ : ℝ) (hR : 0 < R) :
    0 ≤ tailPrice b γ κ R :=
  add_nonneg (mul_nonneg (Real.rpow_nonneg hR.le _) hb.nonneg) (grazingMoment_nn hb _)

theorem tailPrice_zero (hb : FirstMoment b) (hκ : κ < γ) :
    Tendsto (fun n => tailPrice b γ κ (fraction n)) atTop (𝓝 0) := by
  have hp := sub_pos.mpr hκ
  have ht := (Real.continuousAt_rpow_const 0 (γ-κ) (Or.inr hp.le)).tendsto.comp fraction_limit
  simpa only [tailPrice,Function.comp_def,Real.zero_rpow hp.ne',zero_mul,zero_add] using
    (ht.mul_const (ClassicalUpgrade.moment b)).add (grazingMoment_zero hb)

theorem speed_error (b : Angular) (hκ : κ < γ) (hR : 0 < R)
    (e : Event) :
    full b γ e - cutoff b γ R e ≤
      R^(γ-κ)*full b κ e + full b γ e * grazing R e := by
  have hn : 0 ≤ R^(γ-κ)*full b κ e :=
    mul_nonneg (Real.rpow_nonneg hR.le _) ((full b κ).nonneg _)
  have hp : 0 ≤ full b γ e * grazing R e :=
    mul_nonneg ((full b γ).nonneg _) (removed_range _ _).1
  rw [cutoff_eq]
  split_ifs with h
  · rw [sub_self]
    exact add_nonneg hn hp
  rw [sub_zero]
  rcases lt_or_ge (cos R) (cosine e.1 e.2) with ht|ht
  · rw [grazing,removed,if_pos ht,mul_one]
    exact le_add_of_nonneg_left hn
  have hv : speed e.1 < R := lt_of_not_ge fun hv => h ⟨ht,Or.inr hv⟩
  refine le_add_of_le_of_nonneg ?_ hp
  rcases (speed_nonneg e.1).eq_or_lt with hz|hz
  · simpa only [full,isotropic,if_pos hz.symm] using hn
  change full b γ (e.1,e.2) ≤ R^(γ-κ)*full b κ (e.1,e.2)
  rw [full_eq hz.ne',full_eq hz.ne',← mul_assoc]
  have hh := Real.rpow_le_rpow hz.le hv.le (sub_nonneg.mpr hκ.le)
  have he : speed e.1^(γ-κ) * speed e.1^κ = speed e.1^γ := by
    rw [← Real.rpow_add hz,sub_add_cancel]
  exact mul_le_mul_of_nonneg_right
    (he.symm.trans_le (mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hz.le _))) (b.nonneg _)

theorem raw_expected (h : Expected W.law E K) :
    Expected events (fun e => W e * E e) K :=
  ⟨W.pair.law_integrable.mp h.integrable,(W.pair.law_integral E).symm.trans_le h.le⟩

theorem tail_control (hb : FirstMoment b) (hκ : κ < γ) (hR : 0 < R)
    (hm : Measurable E) (hn : ∀ e, 0 ≤ E e) (hK : 0 ≤ K)
    (h : ∀ s, FoldAngle s → Expected ((spinLaw γ).prod volume)
      (fun z => E (eventAt z.2 s z.1)) (K*s))
    (h' : ∀ s, FoldAngle s → Expected ((spinLaw κ).prod volume)
      (fun z => E (eventAt z.2 s z.1)) (K*s)) :
    Expected events (fun e => (full b γ e - cutoff b γ R e)*E e)
      (K * tailPrice b γ κ R) := by
  have h₁ := (raw_expected (sample_expected hb κ hm hn h')).scale
    (Real.rpow_nonneg hR.le (γ-κ))
  have h₂ := raw_expected (grazing_control hb hm hn hK R h)
  refine ((h₁.add h₂).trans (show _ ≤ K * tailPrice b γ κ R from
    le_of_eq (by rw [tailPrice]; ring))).mono
      (((full b γ).measurable.sub (cutoff b γ R).measurable).mul hm)
      (fun e => mul_nonneg (sub_nonneg.mpr (cutoff_le _ _ _ _)) (hn e)) (fun e => ?_)
  exact (mul_le_mul_of_nonneg_right (speed_error b hκ hR e) (hn e)).trans_eq (by ring)

theorem charge_tail (hf : LogSlice h c C a A L) (hγ : VerySoft γ) (hκ : VerySoft κ)
    (h₀ : κ < γ) (hb : FirstMoment b) (hi : information h ≤ H) (hH : 1 ≤ H)
    (ha : Admissible n h ϕ δ K M) (hK : 0 ≤ K) (hj : Tame n J)
    (hd : Affordable n γ δ ε M J) (hd' : Affordable n κ δ ε M J) (hR : 0 < R) :
    Expected events (fun e => (full b γ e - cutoff b γ R e) *
      charge (pull (kernel (n+1) δ) ϕ) h δ e)
      (coefficient K*H*tailPrice b γ κ R) :=
  tail_control hb h₀ hR (charge_meas ha.low.meas hf.continuous.measurable δ)
    (charge_nn (fun v => (ha.low.range v).1) (fun v => (hf.density.pos v).le) _)
    (mul_nonneg (coefficient_pos hK).le (zero_le_one.trans hH))
    (fun _ => charge_control hf hγ hi hH ha hj hd)
    (fun _ => charge_control hf hκ hi hH ha hj hd')

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
