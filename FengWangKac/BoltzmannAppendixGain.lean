import FengWangKac.BoltzmannAppendixTranspose

/-! # A one-sided gain change of variables retaining the speed cutoff -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}

open Decay

def gain (f g : Velocity → ℝ) (ε : ℝ) (v : Velocity) (s : ℝ) (x : Spin) :=
  mask ε s x.1 * (f (v+kick s x)*g (partner v x-kick s x))

def movedGain (f g : Velocity → ℝ) (ε : ℝ) (v : Velocity) (s : ℝ) (x : Spin) :=
  mask ε s x.1 * (f (v+recoil s x)*g (partner v x))

def loss (f g : Velocity → ℝ) (ε : ℝ) (v : Velocity) (s : ℝ) (x : Spin) :=
  mask ε s x.1 * (f v*g (partner v x))

theorem masked_int {P : Spin → ℝ} (hi : Integrable P (spinLaw γ)) (ε s : ℝ) :
    Integrable (fun x => mask ε s x.1 * P x) (spinLaw γ) :=
  hi.bdd_mul (mask_measurable _ _).aestronglyMeasurable
    ⟨1,fun x => (Real.norm_of_nonneg (mask_range ε s x.1).1).trans_le (mask_range ε s x.1).2⟩

theorem moved_int (hf : Input f L) (hg : Input g B) (hγ : VerySoft γ) (v : Velocity) (s : ℝ) :
    Integrable (fun x => f (v+recoil s x)*g (partner v x)) (spinLaw γ) :=
  (hg.partner_int hγ v).bdd_mul
    (hf.continuous.comp (continuous_const.add (continuous_recoil s))).aestronglyMeasurable
    ⟨L,fun _ => hf.abs _⟩

theorem gain_int (hf : Input f L) (hg : Input g B) (hγ : VerySoft γ) (hs : FoldAngle s)
    (ε : ℝ) (v : Velocity) : Integrable (gain f g ε v s) (spinLaw γ) := by
  obtain ⟨T,hT,_,hk,hp⟩ := gain_transform hs.half_pos γ
  have hi := hT.integrable_comp_of_integrable
    ((moved_int hf hg hγ v s).smul_measure ENNReal.ofReal_ne_top)
  simpa only [Function.comp_def,hp,hk,gain] using masked_int hi ε s

theorem gain_lower (hf : Input f L) (hg : Input g B) (hγ : VerySoft γ) (hs : FoldAngle s)
    (ε : ℝ) (v : Velocity) :
    (∫ x, movedGain f g ε v s x ∂spinLaw γ) ≤ ∫ x, gain f g ε v s x ∂spinLaw γ := by
  obtain ⟨T,hT,hr,hk,hp⟩ := gain_transform hs.half_pos γ
  have hi : Integrable (movedGain f g ε v s) (spinLaw γ) :=
    masked_int (moved_int hf hg hγ v s) ε s
  have hj := hi.smul_measure (c := ENNReal.ofReal (gainFactor γ s)) ENNReal.ofReal_ne_top
  have he := integral_preserving hT hj.aestronglyMeasurable
  rw [integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal (zero_le_one.trans (hs.gain_ge hγ))] at he
  have hn : 0 ≤ ∫ x, movedGain f g ε v s x ∂spinLaw γ :=
    integral_nonneg fun x => mul_nonneg (mask_range _ _ _).1 (mul_nonneg (hf.nonneg _) (hg.nonneg _))
  refine (le_mul_of_one_le_left hn (hs.gain_ge hγ)).trans (he.symm.trans_le ?_)
  refine integral_mono (hT.integrable_comp_of_integrable hj) (gain_int hf hg hγ hs ε v) fun x => ?_
  simp only [movedGain,gain,hr,hk,hp]
  exact mul_le_mul_of_nonneg_right (mask_scaled _ _ _) (mul_nonneg (hf.nonneg _) (hg.nonneg _))

theorem loss_int (hg : Input g B) (hγ : VerySoft γ) (f : Velocity → ℝ) (ε : ℝ)
    (v : Velocity) (s : ℝ) : Integrable (loss f g ε v s) (spinLaw γ) :=
  masked_int ((hg.partner_int hγ v).const_mul (f v)) ε s

theorem drift_eq (hf : Input f L) (hg : Input g B) (hγ : VerySoft γ) (hs : FoldAngle s)
    (ε : ℝ) (v : Velocity) :
    drift γ f g ε v s = (∫ x, gain f g ε v s x ∂spinLaw γ) -
      ∫ x, loss f g ε v s x ∂spinLaw γ := by
  rw [← integral_sub (gain_int hf hg hγ hs ε v) (loss_int hg hγ f ε v s)]
  exact integral_congr_ae (ae_of_all _ fun x => mul_sub _ _ _)

end Appendix

end FengWangKac.Boltzmann
