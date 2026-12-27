import FengWangKac.BoltzmannHighQuota

/-! # Counting high-energy velocities away from the colliding labels -/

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
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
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

def omitFraction (m : ℝ) (i j : Fin n) (V : Configuration n) :=
  (∑ k ∈ omitPair i j, highMark m (V k)) / (n:ℝ)

theorem omitFraction_measurable (m : ℝ) (i j : Fin n) : Measurable (omitFraction m i j) := by
  unfold omitFraction
  fun_prop

theorem high_omit_invariant (m : ℝ) (i j : Fin n) (V : Configuration n) (σ : Direction) :
    omitFraction m i j (collide i j V σ) = omitFraction m i j V := by
  unfold omitFraction
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hj := Finset.mem_erase.mp hk
  have hi := Finset.mem_erase.mp hj.2
  rw [collide_unaffected V σ hi.1 hj.1]

theorem high_omit_price (m : ℝ) (V : Configuration n) (i j : Fin n) :
    omitFraction m i j V ≤ highFraction m V ∧
      highFraction m V ≤ omitFraction m i j V + 2/(n:ℝ) := by
  let Z (I : Finset (Fin n)) := ∑ k ∈ I, highMark m (V k)
  have h (I : Finset (Fin n)) (k : Fin n) : Z (I.erase k) ≤ Z I ∧ Z I ≤ Z (I.erase k) + 1 := by
    by_cases hk : k ∈ I
    · have he : Z (I.erase k) + highMark m (V k) = Z I := Finset.sum_erase_add _ _ hk
      rw [← he]
      exact ⟨le_add_of_nonneg_right (highMark_range _ _).1,
        add_le_add le_rfl (highMark_range _ _).2⟩
    simp [Finset.erase_eq_of_notMem hk]
  have hi := h Finset.univ i
  have hj := h (Finset.univ.erase i) j
  rw [show highFraction m V = Z Finset.univ / (n:ℝ) from (div_eq_inv_mul _ _).symm]
  refine ⟨div_le_div_of_nonneg_right (hj.1.trans hi.1) (Nat.cast_nonneg _),?_⟩
  change _ ≤ Z ((Finset.univ.erase i).erase j) / (n:ℝ) + _
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [hi.2,hj.2]) (Nat.cast_nonneg _)

def highWeight (m τ : ℝ) (V : Configuration n) := ramp (highFraction m V / τ)

def highMask (m τ : ℝ) (i j : Fin n) (V : Configuration n) :=
  ramp (omitFraction m i j V / τ)

theorem high_masks (m τ : ℝ) (W : Rate) : Masks (n := n) W (highMask m τ) := by
  intro i j hi
  refine ⟨?_,fun _ => ramp_range _,?_⟩
  · unfold highMask ramp
    exact measurable_const.min (measurable_const.max
      (((omitFraction_measurable m i j).div_const _).sub measurable_const))
  intro z
  rw [Rate.particle_target,highMask,highMask,nextState,high_omit_invariant]

theorem highWeight_zero (hτ : 0 < τ) (hv : V ∉ highRare m τ) : highWeight m τ V = 0 :=
  ramp_zero ((div_le_one hτ).mpr (not_le.mp hv).le)

theorem highWeight_one (hτ : 0 < τ) (hv : V ∉ highGood m τ) : highWeight m τ V = 1 :=
  ramp_one ((le_div_iff₀ hτ).mpr (not_le.mp hv).le)

theorem highMask_le (hτ : 0 < τ) (m : ℝ) (V : Configuration n) (i j : Fin n) :
    highMask m τ i j V ≤ highWeight m τ V :=
  ramp_mono (div_le_div_of_nonneg_right (high_omit_price m V i j).1 hτ.le)

theorem highMask_zero (hτ : 0 < τ) (hv : V ∉ highRare m τ) (i j : Fin n) :
    highMask m τ i j V = 0 :=
  ((highMask_le hτ m V i j).trans_eq (highWeight_zero hτ hv)).antisymm (ramp_range _).1

theorem high_price (hτ : 0 < τ) (m : ℝ) (V : Configuration n) (i j : Fin n) :
    highWeight m τ V - highMask m τ i j V ∈
      Icc 0 ((highRare m τ).indicator (fun _ => 2/((n:ℝ)*τ)) V) := by
  refine ⟨sub_nonneg.mpr (highMask_le hτ m V i j),?_⟩
  by_cases hv : V ∈ highRare m τ
  · rw [indicator_of_mem hv,sub_le_iff_le_add',← div_div]
    exact ramp_gap (by positivity) (by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (high_omit_price m V i j).2 hτ.le)
  rw [indicator_of_notMem hv,highMask_zero hτ hv,highWeight_zero hτ hv,sub_self]

end FengWangKac.Boltzmann
