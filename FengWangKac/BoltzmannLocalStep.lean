import FengWangKac.BoltzmannPacketVacuum
import FengWangKac.BoltzmannUniformSolution

/-! # Preservation of a Gaussian product bound by a single uniformized collision -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Uniformization.Local
open JointEntropyPair Sharp Sharp.Rosenthal Sums

variable {n j : ℕ} {W : Rate} {a A c C B D d K L M R T r s t : ℝ}
variable {u : ℝ → Velocity → ℝ} {f g h ψ : Velocity → ℝ} {v w : Velocity}
variable {P J : Pair → ℝ} {p : Pair} {μ ν : Measure Velocity}
variable {ρ : ℕ → Measure Velocity} {F : ℕ → Velocity → ℝ}
variable {H : Set Velocity} {S : Set Pair} {σ : Direction}

structure Ceiling (f : Velocity → ℝ) (C a : ℝ) : Prop where
  measurable : Measurable f
  nonneg : ∀ v, 0 ≤ f v
  amplitude : 0 < C
  decay : 0 < a
  upper : ∀ v, f v ≤ bell C a v

theorem Ceiling.bound (hf : Ceiling f C a) (v : Velocity) : ‖f v‖ ≤ C := by
  rw [Real.norm_of_nonneg (hf.nonneg v)]
  exact (hf.upper v).trans (mul_le_of_le_one_right hf.amplitude.le
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hf.decay.le) (sq_nonneg _))))

theorem Ceiling.int (hf : Ceiling f C a) : Integrable f := by
  refine ((gaussian_integrable_velocity hf.decay).const_mul C).mono'
    hf.measurable.aestronglyMeasurable (ae_of_all _ fun v => ?_)
  exact (Real.norm_of_nonneg (hf.nonneg v)).trans_le (hf.upper v)

theorem Ceiling.product_le (hf : Ceiling f C a) (hg : Ceiling g B a) (p : Pair) :
    product f g p ≤ C*B*pairBell a p := by
  refine (mul_le_mul (hf.upper p.1) (hg.upper p.2) (hg.nonneg _)
    (mul_nonneg hf.amplitude.le (exp_pos _).le)).trans_eq ?_
  rw [bell,bell,pairBell,energy,mul_add,Real.exp_add]
  ring

theorem Ceiling.product_meas (hf : Ceiling f C a) (hg : Ceiling g B a) :
    Measurable (product f g) :=
  (hf.measurable.comp measurable_fst).mul (hg.measurable.comp measurable_snd)

theorem Ceiling.product_bound (hf : Ceiling f C a) (hg : Ceiling g B a) (p : Pair) :
    ‖product f g p‖ ≤ C*B := by
  rw [product,norm_mul]
  exact mul_le_mul (hf.bound _) (hg.bound _) (norm_nonneg _) hf.amplitude.le

theorem positive_step (hw : Clock W L) (hp : ∀ p, 0 ≤ P p) (p : Pair) :
    0 ≤ step W L P p :=
  mul_nonneg (inv_pos.mpr hw.positive).le (add_nonneg
    (mul_nonneg (hw.hold_nonneg _) (hp _))
    (integral_nonneg fun _ => mul_nonneg (W.nonneg _) (hp _)))

theorem ceiling_step (hw : Clock W L) (hf : Ceiling f C a) (hg : Ceiling g B a) (p : Pair) :
    step W L (product f g) p ≤ C*B*pairBell a p := by
  let D := C*B*pairBell a p
  have hi : Integrable (fun σ => W (p,σ)) surface := hw.bounded.integrable p
  have he : gain W (product f g) p ≤ W.pair.frequency p * D := by
    have hc := hw.gain_integrable (hf.product_meas hg) (hf.product_bound hg) p
    refine (integral_mono hc (hi.mul_const D) (fun σ => ?_)).trans_eq ?_
    · refine mul_le_mul_of_nonneg_left ?_ (W.nonneg _)
      simpa only [D,pairBell,energy_outgoing] using hf.product_le hg (outgoing p σ)
    rw [integral_mul_const]
    rfl
  rw [step,inv_mul_le_iff₀ hw.positive]
  refine (add_le_add (mul_le_mul_of_nonneg_left (hf.product_le hg p)
    (hw.hold_nonneg p)) he).trans_eq ?_
  unfold hold D
  ring

end Uniformization.Local

end FengWangKac.Boltzmann
