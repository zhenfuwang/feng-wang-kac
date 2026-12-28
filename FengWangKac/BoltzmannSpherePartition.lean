import FengWangKac.BoltzmannSphereEntropy

/-! # Controlling the error of a frozen slope on short time intervals -/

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

namespace Primitive

variable {g z : ℝ → ℝ} {a b : ℝ}

theorem subinterval (hg : IntervalIntegrable g volume 0 T)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) : IntervalIntegrable g volume a b := by
  apply hg.mono_set
  rw [uIcc_of_le hab,uIcc_of_le (ha.trans (hab.trans hb))]
  exact Icc_subset_Icc ha hb

theorem integral_partition (hδ : 0 < δ) (hT : 0 ≤ T) (f : ℝ → ℝ)
    (h : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ T → b - a ≤ δ →
      |f b - f a| ≤ ∫ s in a..b, g s)
    (hg : IntervalIntegrable g volume 0 T) :
    |f T - f 0| ≤ ∫ s in (0:ℝ)..T, g s := by
  have step (n : ℕ) (b : ℝ) (hb : 0 ≤ b) (ht : b ≤ T) (hn : b ≤ n * δ) :
      |f b - f 0| ≤ ∫ s in (0:ℝ)..b, g s := by
    induction n generalizing b with
    | zero =>
      simp only [Nat.cast_zero,zero_mul] at hn
      simp [hb.antisymm hn |>.symm]
    | succ n ih =>
      rcases hb.eq_or_lt with he|hp
      · simp [← he]
      rcases le_total b δ with h₁|h₁
      · exact h 0 b le_rfl hp ht (by simpa using h₁)
      have h₂ : b-δ ≤ n * δ := by push_cast at hn; linarith
      have h₃ := sub_nonneg.mpr h₁
      have h₄ := sub_lt_self b hδ
      have h₅ := h₄.le.trans ht
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (subinterval hg le_rfl h₃ h₅) (subinterval hg h₃ h₄.le ht)]
      refine (abs_sub_le (f b) (f (b - δ)) (f 0)).trans ?_
      rw [add_comm]
      exact add_le_add (ih _ h₃ h₅ h₂) (h _ _ h₃ h₄ ht (by linarith))
  obtain ⟨n,hn⟩ := exists_nat_gt (T / δ)
  exact step n T hT le_rfl ((div_lt_iff₀ hδ).mp hn).le

theorem integral_slope_error {w : ℝ → ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) (hw : b - a ≤ δ)
    (hg : IntervalIntegrable g volume 0 T)
    (hi : IntervalIntegrable (fun s => (w s) * g s) volume 0 T)
    (he : ∀ t ∈ Icc 0 T, z t = z 0 + ∫ s in (0:ℝ)..t, g s)
    (hd : ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T, dist x y ≤ δ → dist (w x) (w y) ≤ ε)
    {c : ℝ} (hc : c ∈ Icc a b) :
    |(w c) * (z b - z a) - ∫ s in a..b, (w s) * g s| ≤
      ∫ s in a..b, ε * |g s| := by
  have hz : z b - z a = ∫ s in a..b, g s := by
    rw [he b ⟨ha.trans hab,hb⟩,he a ⟨ha,hab.trans hb⟩,add_sub_add_left_eq_sub]
    exact intervalIntegral.integral_interval_sub_left (subinterval hg le_rfl (ha.trans hab) hb)
      (subinterval hg le_rfl ha (hab.trans hb))
  have hi' := subinterval hg ha hab hb
  rw [hz,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hi'.const_mul _) (subinterval hi ha hab hb),
    ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le hab ?_ (hi'.abs.const_mul ε)
  filter_upwards with s hs
  have hs' : s ∈ Icc a b := Ioc_subset_Icc_self hs
  have hd' := hd c (Icc_subset_Icc ha hb hc) s (Icc_subset_Icc ha hb hs') (by
    rw [Real.dist_eq]
    exact abs_le.mpr (by constructor <;> linarith [hs'.1,hs'.2,hc.1,hc.2]))
  rw [Real.dist_eq] at hd'
  rw [← sub_mul,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_right hd' (abs_nonneg _)

end Primitive

end HardRelaxation

end FengWangKac.Boltzmann
