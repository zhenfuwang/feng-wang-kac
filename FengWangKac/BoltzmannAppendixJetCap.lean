import FengWangKac.BoltzmannAppendixTailSquare
import FengWangKac.BoltzmannImpactFlux
import FengWangKac.BoltzmannCollisionTerm
import FengWangKac.BoltzmannAppendixWeight

/-! # Scaled derivative and polynomial bounds for the angularly regularized problem -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}

/-- The same cap controls both the uniform norm and the polynomial tail. -/
def shield (R : ℝ) (v : Velocity) := min 1 (R * tail 8 v)

theorem shield_nonneg (hR : 0 ≤ R) (v : Velocity) : 0 ≤ shield R v :=
  le_min zero_le_one (mul_nonneg hR (tail_pos _ _).le)

theorem shield_one (R : ℝ) (v : Velocity) : shield R v ≤ 1 := min_le_left _ _

theorem shield_tail (R : ℝ) (v : Velocity) : shield R v ≤ R * tail 8 v := min_le_right _ _

structure Cap (f : Velocity → ℝ) (K R : ℝ) : Prop where
  continuous : Continuous f
  nonneg : 0 ≤ K
  radius : 0 ≤ R
  le : ∀ v, |f v| ≤ K * shield R v

theorem Cap.sup (hf : Cap f K R) : SupBound f K :=
  ⟨hf.continuous,fun v => (hf.le v).trans (mul_le_of_le_one_right hf.nonneg (shield_one R v))⟩

theorem Cap.mono (hf : Cap f K R) (hk : K ≤ K') : Cap f K' R :=
  ⟨hf.continuous,hf.nonneg.trans hk,hf.radius,fun v =>
    (hf.le v).trans (mul_le_mul_of_nonneg_right hk (shield_nonneg hf.radius v))⟩

theorem Cap.add (hf : Cap f K R) (hg : Cap g K' R) : Cap (fun v => f v + g v) (K+K') R :=
  ⟨hf.continuous.add hg.continuous,add_nonneg hf.nonneg hg.nonneg,hf.radius,
    fun v => (abs_add_le _ _).trans ((add_le_add (hf.le v) (hg.le v)).trans_eq
      (add_mul _ _ _).symm)⟩

theorem Cap.scale (hf : Cap f K R) (c : ℝ) : Cap (fun v => c*f v) (|c| * K) R := by
  refine ⟨continuous_const.mul hf.continuous,mul_nonneg (abs_nonneg _) hf.nonneg,hf.radius,
    fun v => ?_⟩
  rw [abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.le v) (abs_nonneg c)

/-- The derivative scale and tail radius do not enter the local lifespan. -/
def Guard : ℕ → (Velocity → ℝ) → ℝ → ℝ → ℝ → Prop
  | 0, f, K, _, R => Cap f K R
  | n+1, f, K, L, R => Cap f K R ∧ Differentiable ℝ f ∧
      ∀ i, Guard n (D (basis i) f) (K*L) L R

namespace Guard

theorem cap (hf : Guard n f K L R) : Cap f K R := by
  cases n with
  | zero => exact hf
  | succ n => exact hf.1

theorem diff (hf : Guard (n+1) f K L R) : Differentiable ℝ f := hf.2.1

theorem direction (hf : Guard (n+1) f K L R) (i : Fin 3) :
    Guard n (D (basis i) f) (K*L) L R := hf.2.2 i

theorem smooth (hf : Guard n f K L R) : ContDiff ℝ n f := by
  induction n generalizing f K with
  | zero => simpa using hf.cap.continuous
  | succ n ih => exact smooth_of_directions hf.diff (fun i => ih (hf.direction i))

theorem first (hf : Guard (n+1) f K L R) (v : Velocity) :
    ‖fderiv ℝ f v‖ ≤ 3*(K*L*shield R v) :=
  first_basis_bound (fun i => (hf.direction i).cap.le v)

theorem firstBound (hf : Guard (n+1) f K L R) (hk : K ≤ M) (hd : 3*(K*L) ≤ M) :
    FirstBound f M := by
  refine ⟨(hf.cap.mono hk).sup,hf.smooth.of_le (by simp),fun v => ?_⟩
  exact (first_basis_bound (fun i => (hf.direction i).cap.sup.bound v)).trans hd

theorem mono (hf : Guard n f K L R) (hl : 0 ≤ L) (hk : K ≤ K') : Guard n f K' L R := by
  induction n generalizing f K K' with
  | zero => exact hf.cap.mono hk
  | succ n ih => exact ⟨hf.cap.mono hk,hf.diff,fun i => ih (hf.direction i)
      (mul_le_mul_of_nonneg_right hk hl)⟩

theorem truncate (hf : Guard (n+1) f K L R) : Guard n f K L R := by
  induction n generalizing f K with
  | zero => exact hf.cap
  | succ n ih => exact ⟨hf.cap,hf.diff,fun i => ih (hf.direction i)⟩

end Guard

end Regularized
end Appendix

end FengWangKac.Boltzmann
