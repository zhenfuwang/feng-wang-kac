import FengWangKac.BoltzmannUniformProbability

/-! # Wild series for an arbitrary bounded collision frequency -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : Velocity → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}
variable {U' V' a' b' c' d' : Configuration n}
variable {P₁ P₂ : Pair → ℝ} {A₁ A₂ : Set Pair} {T₁ T₂ : ℝ} {x₀ y₀ z₀ : Velocity}
open scoped ContDiff
variable {H₁ H₂ H₃ : Set Velocity} {A₃ A₄ : Set Pair}

namespace Uniformization
variable {Φ₀ : Pair → ℝ} {ρ₁ ρ₂ : Measure Pair} {m₁ : ℕ → Measure Velocity}
variable {curve curve' : ℝ → Measure Velocity} {ι : Type*} {weights : ι → ℝ} {laws : ι → Measure Velocity}

def tree (W : Rate) (L : ℝ) (μ : Measure Velocity) : ℕ → Measure Velocity
  | 0 => μ
  | n+1 => mixture (uniformCoeff n) fun i =>
      update W L (tree W L μ i.val) (tree W L μ (n-i.val))
termination_by n => n
decreasing_by all_goals omega

theorem tree_induction (W : Rate) (L : ℝ) {H : Measure Velocity → Prop}
    (h0 : H μ) (h : ∀ μ ν, H μ → H ν → H (update W L μ ν))
    (ha : ∀ n (m : Fin (n+1) → Measure Velocity), (∀ i, H (m i)) →
      H (mixture (uniformCoeff n) m)) (n : ℕ) : H (tree W L μ n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rwa [tree]
    | succ n =>
      rw [tree]
      exact ha n _ fun i => h _ _ (ih i.val i.isLt) (ih (n-i.val) (by omega))

theorem tree_prob [IsProbabilityMeasure μ] (hb : Clock W L) (n : ℕ) :
    IsProbabilityMeasure (tree W L μ n) :=
  tree_induction W L (H := IsProbabilityMeasure) inferInstance
    (fun _ _ _ _ => Clock.update_prob hb)
    (fun n _ => mixture_prob (uniformCoeff_nonneg n) (uniformCoeff_sum n)) n

def trajectory (W : Rate) (L : ℝ) (μ : Measure Velocity) (t : ℝ) :=
  mixture (wildCoeff (1-exp (-L*t))) (tree W L μ)

theorem parameter_range (hb : Clock W L) (ht : 0 ≤ t) : 1-exp (-L*t) ∈ Ico (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hb.positive.le) ht)),sub_lt_self _ (exp_pos _)⟩

theorem trajectory_prob [IsProbabilityMeasure μ] (hb : Clock W L) (ht : 0 ≤ t) :
    IsProbabilityMeasure (trajectory W L μ t) :=
  mixture_prob (wildCoeff_nonneg (parameter_range hb ht)) (wildCoeff_sum (parameter_range hb ht))
    (tree_prob hb)

theorem trajectory_zero (W : Rate) (L : ℝ) (μ : Measure Velocity) : trajectory W L μ 0 = μ := by
  ext s hs
  rw [trajectory,mixture,Measure.sum_apply _ hs,tsum_eq_single 0]
  · simp [wildCoeff,tree]
  intro i hi
  simp [wildCoeff,zero_pow hi]

end Uniformization

end FengWangKac.Boltzmann
