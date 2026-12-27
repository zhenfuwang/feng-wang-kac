import FengWangKac.BoltzmannLocalMixture

/-! # Gaussian envelopes for every generation of the binary collision tree -/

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

theorem generation_cost (hc : 0 < C) (hd : 0 < D) (he : C*factor a ≤ D)
    (i : Fin (n+1)) :
    C * D^i.val * (C * D^(n-i.val)) * factor a ≤ C * D^(n+1) := by
  have hh : i.val + (n-i.val) = n := by omega
  calc
    _ = (C * D^n) * (C * factor a) := by
      conv => rhs; lhs; rhs; arg 2; rw [← hh]
      rw [pow_add]
      ring
    _ ≤ (C * D^n) * D := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by rw [pow_succ,mul_assoc]

theorem generation (hw : Clock W L) (hf : Ceiling f C a) (hd : 0 < D)
    (he : C*factor a ≤ D) (n : ℕ) :
    ∃ g, Ceiling g (C*D^n) a ∧ velocityLaw g = tree W L (velocityLaw f) n ∧
      (n = 0 → g = f) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact ⟨f,by simpa using hf,by rw [tree],fun _ => rfl⟩
    | succ n =>
      choose G hG hμ _ using ih
      let R (i : Fin (n+1)) := child W L (G i.val i.isLt) (G (n-i.val) (by omega))
      have hc := hf.amplitude
      have hp : 0 < C*D^(n+1) := by positivity
      have hr (i : Fin (n+1)) : Ceiling (R i) (C*D^(n+1)) a :=
        child_ceiling hw (hG i.val i.isLt) (hG (n-i.val) (by omega)) hp
          (generation_cost hc hd he i)
      refine ⟨_,mix_ceiling (uniformCoeff_nonneg n) (uniformCoeff_sum n) hp hf.decay hr,
        ?_,by simp⟩
      rw [tree]
      apply mixture_law (uniformCoeff_nonneg n) (fun i => (hr i).measurable)
        (fun i => (hr i).nonneg) (fun _ => (hasSum_fintype _).summable)
      intro i
      unfold R
      rw [child_law hw (hG i.val i.isLt)
        (hG (n-i.val) (by omega)), hμ, hμ]

theorem trees (hw : Clock W L) (hf : Ceiling f C a) :
    ∃ D, 1 ≤ D ∧ ∃ F : ℕ → Velocity → ℝ, F 0 = f ∧ (∀ n, Ceiling (F n) (C*D^n) a) ∧
      ∀ n, velocityLaw (F n) = tree W L (velocityLaw f) n := by
  let D := max 1 (C*factor a)
  have h : 1 ≤ D := le_max_left _ _
  choose F hF hμ h₀ using generation hw hf (zero_lt_one.trans_le h) (le_max_right _ _)
  exact ⟨D,h,F,h₀ 0 rfl,hF,hμ⟩

end Uniformization.Local

end FengWangKac.Boltzmann
