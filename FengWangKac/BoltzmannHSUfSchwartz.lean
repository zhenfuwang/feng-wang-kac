import FengWangKac.BoltzmannHSUfSmooth
import Mathlib.Analysis.Distribution.SchwartzSpace

/-! # The positive-time solution takes values in Schwartz space -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade.HigherOrder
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

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] {F : Velocity → U}

theorem jet_decay (hf : Jet k d F M) (v : Velocity) :
    ‖iteratedFDeriv ℝ d F v‖ ≤ M * tail k v := by
  induction d generalizing U with
  | zero => rw [norm_iteratedFDeriv_zero]; exact hf.value _
  | succ d ih => rw [← norm_iteratedFDeriv_fderiv]; exact ih hf.derivative

theorem jet_seminorm (hf : Jet k d F M) (v : Velocity) :
    ‖v‖^k * ‖iteratedFDeriv ℝ d F v‖ ≤ M := by
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_le_bracket v) k)
    (jet_decay hf v) (norm_nonneg _) (pow_nonneg (bracket_pos _).le _)).trans_eq ?_
  rw [tail,mul_left_comm,mul_inv_cancel₀ (pow_ne_zero _ (bracket_pos _).ne'),mul_one]

open scoped SchwartzMap

theorem seminorm_le {F : 𝓢(Velocity, U)} (hf : Jet k d F M) :
    SchwartzMap.seminorm ℝ k d F ≤ M :=
  SchwartzMap.seminorm_le_bound _ _ _ _ hf.nonneg (jet_seminorm hf)

/-- Canonical positive-time Schwartz representative with no change of
version in either variable. -/
def profile (hu : Regular b γ u) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ (π/2) l D) (t : ℝ) (ht : 0 < t) : 𝓢(Velocity, ℝ) where
  toFun := u t
  smooth' := global_smooth hu hγ hb ht
  decay' := by
    intro k d
    obtain ⟨M,_,hm⟩ := global_rapid hu hγ hb k d ht le_rfl
    exact ⟨M,jet_seminorm (hm t (left_mem_Icc.mpr le_rfl))⟩

theorem profile_apply (hu : Regular b γ u) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ (π/2) l D) (t : ℝ) (ht : 0 < t) (v : Velocity) :
    profile hu hγ hb t ht v = u t v := rfl

theorem profile_seminorm (hu : Regular b γ u) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ (π/2) l D) (k d : ℕ) (hτ : 0 < τ) (hT : τ ≤ T) :
    ∃ M > 0, ∀ t, ∀ ht : t ∈ Icc τ T,
      SchwartzMap.seminorm ℝ k d (profile hu hγ hb t (hτ.trans_le ht.1)) ≤ M := by
  obtain ⟨M,hM,hm⟩ := global_rapid hu hγ hb k d hτ hT
  exact ⟨M,hM,fun t ht => seminorm_le (hm t ht)⟩

end Appendix.ClassicalUpgrade.HigherOrder
end FengWangKac.Boltzmann
