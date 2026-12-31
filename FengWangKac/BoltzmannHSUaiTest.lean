import FengWangKac.BoltzmannHSUaiInterpolation

/-! # Fractional dual estimates for every viscosity limit -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace

namespace FengWangKac.Boltzmann.Continuation.Viscosity.FluxSpace
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {I α Q₀ q p x y z F G r₀ : ℝ}
variable {X : Spin}
variable {P : Spin × Velocity → ℝ}
open Fisher.Temporal.Dual

def price (b : Angular) (γ α B I : ℝ) :=
  rateCost γ α B I * ∫ s, s ^ α ∂angleMeasure b

def Tested (W : Rate) (f : Velocity → ℝ) (α K : ℝ) :=
  ∀ g : Velocity → ℝ, Admissible g →
    Expected W.law (fun x => |difference f x| * g (before x).1 ^ (2-α)) K

theorem of_spin (hb : b.Folded) (hβ : Integrable (fun s : ℝ => s ^ α) (angleMeasure b))
    (hf : Measurable f)
    (h : ∀ g, Admissible g → ∀ s, FoldAngle s → Expected ((spinLaw κ).prod volume)
      (fun z => |Decay.spinChange f z.2 s z.1| * g z.2 ^ (2-α))
      (rateCost γ α B I * s ^ α)) :
    Tested (full b κ) f α (price b γ α B I) := by
  intro g hg
  let F (x : Event) := |difference f x| * g (before x).1 ^ (2-α)
  have hm : Measurable F := (difference_meas hf).abs.mul
    ((hg.meas.comp measurable_fst.fst).pow_const _)
  have hn (x : Event) : 0 ≤ F x := mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (hg.nn _) _)
  have hi (s : ℝ) (hs : FoldAngle s) : Expected ((spinLaw κ).prod volume)
      (fun z => F (eventAt z.2 s z.1)) (rateCost γ α B I*s^α) := by
    have hh := h g hg s hs
    have he : (fun z : Spin × Velocity => |Decay.spinChange f z.2 s z.1| * g z.2 ^ (2-α))
        =ᵐ[(spinLaw κ).prod volume] (fun z => F (eventAt z.2 s z.1)) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (spinLaw_pos κ)] with z hz
      unfold F
      rw [difference_eq _ _ _ hz]
      rfl
    exact ⟨hh.integrable.congr he,(integral_congr_ae he.symm).trans_le hh.le⟩
  have hq : 0 ≤ᵐ[angleMeasure b] fun s => rateCost γ α B I*s^α :=
    (angleMeasure_range hb).mono fun s hs =>
      (integral_nonneg (μ := (spinLaw κ).prod volume)
        (fun z => hn (eventAt z.2 s z.1))).trans (hi s hs).le
  have hk : 0 ≤ price b γ α B I := by
    rw [price,← integral_const_mul]
    exact integral_nonneg_of_ae hq
  refine expected_extended hm hn hk ?_
  rw [law_spin _ _ hm.ennreal_ofReal,price,← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal (hβ.const_mul _) hq]
  apply lintegral_mono_ae
  filter_upwards [angleMeasure_range hb] with s hs
  exact extended_expected (fun _ => hn _) (hi s hs)

theorem tested (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hκ : κ ∈ Icc γ (-2)) (hα : α ∈ Ioo (0:ℝ) 1) (h₀ : -2-γ < α)
    (hB : Expected volume (fun v => f v^3) B) (hi : information f ≤ I)
    (hb : b.Folded) (hβ : Integrable (fun s : ℝ => s ^ α) (angleMeasure b)) :
    Tested (full b κ) f α (price b γ α B I) :=
  of_spin hb hβ hf.continuous.measurable fun _ hg _ hs =>
    amplitude_bound hf hγ hκ hα h₀ hB hi hg hs

theorem tested_limit (H : S.Limit φ u) (ht : 0 ≤ t)
    (hα : α ∈ Ioo (0:ℝ) 1) (h₀ : -2-γ < α)
    (hβ : Integrable (fun s : ℝ => s ^ α) (angleMeasure b)) :
    Tested (full b γ) (u t) α (price b γ α (cubicCap f) (information f)) := by
  refine of_spin S.base.folded hβ (H.density t ht).measurable (fun g hg s hs => ?_)
  have hw := ((H.varying ht).orbital γ s).abs_test
    ((hg.meas.comp measurable_snd).pow_const (2-α))
  simp only [orbitChange_eq] at hw
  apply hw.expect (fun z => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (hg.nn _) _))
    (fun n z => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (hg.nn _) _))
  intro n
  obtain ⟨_,_,_,_,_,hf⟩ := S.slice (φ n) ht
  exact amplitude_bound hf S.soft ⟨le_rfl,S.soft.2⟩ hα h₀ (S.cubic _ ht) (S.information _ ht)
    hg hs

end FengWangKac.Boltzmann.Continuation.Viscosity.FluxSpace
