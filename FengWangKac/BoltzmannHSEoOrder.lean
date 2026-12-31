import FengWangKac.BoltzmannHSEnSharp
import FengWangKac.BoltzmannHSUjBand
import FengWangKac.BoltzmannHSLmScheme

/-! # Angular laws with a common lower kernel -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
open Fisher.LocalCap

structure Dominates (b b' : Angular) (Y : ℝ) : Prop where
  power : ∃ β ν l D, PowerAngles b' β ν (π/2) l D
  lower : ∀ x, b x ≤ b' x
  upper : b'.betaTwo ≤ Y

theorem Dominates.refl (hb : PowerAngles b β ν₀ (π/2) l D) :
    Dominates b b b.betaTwo :=
  ⟨⟨_,_,_,_,hb⟩,fun _ => le_rfl,le_rfl⟩

theorem Dominates.of_scheme (S : Viscosity.Scheme b γ f) (n : ℕ) :
    Dominates b (S.law n) (b.betaTwo+S.extra.betaTwo) := by
  obtain ⟨_,_,_,_,h,_⟩ := S.angular n
  have hm := S.range n
  refine ⟨⟨_,_,_,_,h⟩,fun x => ?_,?_⟩
  · rw [S.adds n x]
    exact le_add_of_nonneg_right (mul_nonneg hm.1.le (S.extra.nonneg x))
  rw [(S.adds n).second]
  exact add_le_add le_rfl (mul_le_of_le_one_left S.extra.second_pos.le hm.2)

theorem Dominates.folded (h : Dominates b b' Y) : b'.Folded := by
  obtain ⟨_,_,_,_,hp⟩ := h.power
  exact hp.folded

theorem Dominates.diss (h : Dominates b b' Y) (hb : b.Folded)
    (hγ : VerySoft γ) (hf : LogSlice f c C a A L) :
    Fisher.Center.diss b γ f ≤ Fisher.Center.diss b' γ f := by
  apply (ENNReal.ofReal_le_ofReal_iff (Fisher.Center.diss_nonneg b' γ hf.density)).mp
  rw [← lossOn_integral hf hb hγ,← lossOn_integral hf h.folded hγ]
  exact lintegral_mono fun _ => mul_le_mul_left' (lintegral_mono fun _ =>
    mul_le_mul_right' (ENNReal.ofReal_le_ofReal (h.lower _)) _) _

theorem Dominates.band_mass (h : Dominates b b' Y) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hr : 0 < r) (he : 2*r ≤ π/2) :
    angleMeasure b' (band r) ≠ ⊤ ∧
      bandCost l 1 ν₀ * r^(-ν₀) ≤ (angleMeasure b').real (band r) := by
  obtain ⟨_,_,_,_,hp⟩ := h.power
  have hn := (band_measure hp hr he).1
  have hh := peak_band hb (show (0:ℝ)<1 by norm_num) (inv_pos.mpr hr)
    (by rw [one_div,inv_inv]; exact he)
  rw [one_div,inv_inv,Real.inv_rpow hr.le,← Real.rpow_neg hr.le] at hh
  refine ⟨hn,hh.2.trans (ENNReal.toReal_mono hn ?_)⟩
  rw [angleMeasure,angleMeasure,band,withDensity_apply _ measurableSet_Ioc,
    withDensity_apply _ measurableSet_Ioc]
  exact lintegral_mono fun _ => ENNReal.ofReal_le_ofReal (h.lower _)


end FengWangKac.Boltzmann.Continuation.Partial
