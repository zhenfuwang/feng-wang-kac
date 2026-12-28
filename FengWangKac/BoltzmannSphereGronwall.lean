import FengWangKac.BoltzmannSphereConvexChain
import FengWangKac.BoltzmannLogGronwall

/-! # Exponential decay of a nonnegative integral primitive -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HardRelaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x y z x' y' z' U B' N P Y₀ η δ₀ μ₀ ξ ρ θ₀ h₀ k₀ : ℝ}
variable {u₀ u₁ v₀ v₁ w₀ w₁ z₀ z₁ : ℝ} {e : Event} {h : Velocity → ℝ}
variable {zv : Velocity} {seq : ℕ → Velocity → ℝ}
open Metric
variable {U₀ : Orthogonal} {T₀ T₁ T₂ : Velocity → Velocity} {w' v' z'v : Velocity}
variable {κ : Velocity → ℝ} {φ : ℕ → ℕ} {μ' : Measure Pair}
variable {scale : ℕ → ℝ} {seq' : ℕ → Velocity → ℝ}

theorem decay_primitive (hT : 0 ≤ T) (hδ : 0 < δ)
    (hp : ∀ s ∈ Icc 0 T, 0 ≤ H s) (hi : IntervalIntegrable J volume 0 T)
    (he : ∀ s ∈ Icc 0 T, H s = H 0 + ∫ r in (0:ℝ)..s, J r)
    (hd : ∀ s ∈ Icc 0 T, J s ≤ -δ * H s) :
    H T ≤ H 0 * exp (-δ * T) := by
  rcases le_or_gt (H T) 0 with h|h
  · exact h.trans (mul_nonneg (hp 0 (left_mem_Icc.mpr hT)) (exp_pos _).le)
  have ht (s : ℝ) (hs : s ∈ Icc 0 T) : 0 < H s := by
    apply h.trans_le
    rw [he T (right_mem_Icc.mpr hT),he s hs,add_le_add_iff_left,← sub_nonpos,
      intervalIntegral.integral_interval_sub_left hi (Primitive.subinterval hi le_rfl hs.1 hs.2),
      ← neg_nonneg,← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_nonneg hs.2 fun r hr =>
      neg_nonneg.mpr ((hd r ⟨hs.1.trans hr.1,hr.2⟩).trans
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) (hp r ⟨hs.1.trans hr.1,hr.2⟩)))
  have hg := log_gronwall (k := fun _ => -δ) hT ht hi intervalIntegrable_const he
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => hd s (Ioc_subset_Icc_self hs))
  rwa [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm T] at hg

end HardRelaxation

end FengWangKac.Boltzmann
