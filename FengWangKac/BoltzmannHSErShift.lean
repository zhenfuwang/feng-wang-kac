import FengWangKac.BoltzmannHSErFrame

/-! # Recoil variables for two signed factors -/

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

open Appendix.Regularized Decay
variable {c₀ A₀ Λ : ℝ}
open Viscosity Appendix.ClassicalUpgrade
open Appendix.ClassicalUpgrade.HigherOrder
namespace Smoothing

variable {ν₁ μ α₀ Λ₀ W H : ℝ} {β₁ : ℝ → ℝ}
variable {ξ ξ' y₀ y₁ y₂ : Velocity} {J : Spin}
open Appendix.ClassicalUpgrade.HigherOrder.Spacetime
variable {xs ys zs : List Velocity} {i j' n' : ℕ}
def movedPair (f g : Velocity → ℝ) (v : Velocity) (s : ℝ) (J : Spin) :=
  f (v+recoil s J) * g (partner v J)

theorem partner_int (hg : Second 8 g M) (hγ : VerySoft γ) (v : Velocity) :
    Integrable (fun J => g (partner v J)) (spinLaw γ) := by
  refine ((spin_tail hγ hγ le_rfl v).integrable.const_mul M).mono'
    (hg.continuous.comp (continuous_partner continuous_const continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun J => ?_)
  rw [Real.norm_eq_abs]
  exact (hg.value _).trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (tail_pos _ _).le (spinWeight_one _)) hg.nonneg)

theorem moved_int (hf : Second 8 f L) (hg : Second 8 g M) (hγ : VerySoft γ)
    (v : Velocity) (s : ℝ) : Integrable (movedPair f g v s) (spinLaw γ) :=
  (partner_int hg hγ v).bdd_mul
    (hf.continuous.comp (continuous_const.add (continuous_recoil s))).aestronglyMeasurable
    ⟨L,fun _ => (Real.norm_eq_abs _).trans_le (Third.uniform_value hf _)⟩

theorem exchange_eq (hf : Second 8 f L) (hg : Second 8 g M) (hγ : VerySoft γ)
    (v : Velocity) (hs : 0 < cos (s/2)) :
    Integrable (exchange f g v s) (spinLaw γ) ∧
    (∫ J, exchange f g v s J ∂spinLaw γ) =
      gainFactor γ s * (∫ J, movedPair f g v s J ∂spinLaw γ) -
      ∫ J, f v * g (partner v J) ∂spinLaw γ := by
  have hi : Integrable (fun J => f (v+kick s J) * g (partner v J - kick s J)) (spinLaw γ) := by
    obtain ⟨T,hT,_,hk,hp⟩ := gain_transform hs γ
    have hj := hT.integrable_comp_of_integrable
      ((moved_int hf hg hγ v s).smul_measure ENNReal.ofReal_ne_top)
    simpa only [Function.comp_def,movedPair,hp,hk] using hj
  have hj := (partner_int hg hγ v).const_mul (f v)
  refine ⟨hi.sub' hj,?_⟩
  unfold exchange
  rw [integral_sub hi hj]
  congr 1
  exact gain_formula hs γ v (F := fun p => f (v+p.2) * g p.1)
    ((hf.continuous.measurable.comp (measurable_const.add measurable_snd)).mul
      (hg.continuous.measurable.comp measurable_fst))

def angularProduct (γ s : ℝ) (f g : Velocity → ℝ) (v : Velocity) (J : Spin) :=
  Third.mirror γ s J f v * g (partner v J)

theorem pair_angle (hf : Second 8 f L) (hg : Second 8 g M) (hγ : VerySoft γ)
    (v : Velocity) (hs : FoldAngle s) :
    Integrable (angularProduct γ s f g v) (spinLaw γ) ∧
    pairAngle γ f g v s = ∫ J, angularProduct γ s f g v J ∂spinLaw γ := by
  have hn : 0 < cos (-s/2) := by rw [neg_div,Real.cos_neg]; exact hs.half_pos
  have h₁ := exchange_eq hf hg hγ v hs.half_pos
  have h₂ := exchange_eq hf hg hγ v hn
  have he : angularProduct γ s f g v = fun J => gainFactor γ s *
      (movedPair f g v s J + movedPair f g v (-s) J) - 2*(f v*g (partner v J)) := by
    funext J
    have ht : recoil (-s) J = -recoil s J := by rw [recoil,recoil,neg_div,Real.tan_neg,neg_smul]
    unfold angularProduct Third.mirror movedPair
    rw [ht]
    ring
  have hi := moved_int hf hg hγ v s
  have hj := moved_int hf hg hγ v (-s)
  have hk := (partner_int hg hγ v).const_mul (f v)
  have ho : gainFactor γ (-s) = gainFactor γ s := by
    rw [gainFactor,neg_div,Real.cos_neg,gainFactor]
  rw [he]
  refine ⟨((hi.add'' hj).const_mul _).sub' (hk.const_mul _),?_⟩
  rw [pairAngle,integral_add h₁.1 h₂.1,h₁.2,h₂.2,ho,
    integral_sub ((hi.add'' hj).const_mul _) (hk.const_mul _)]
  simp_rw [integral_const_mul,integral_add hi hj]
  ring


end Smoothing

end FengWangKac.Boltzmann.Continuation.Partial
