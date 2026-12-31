import FengWangKac.BoltzmannRestartRoot

/-! # Absorbing the polynomial losses of the two-particle reduction -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.Restart
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Appendix
open Sharp.Rosenthal
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {Z₀ : ℝ → ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}
variable {size : ℕ → ℕ} {m₀ j₁ k₁ : ℕ} {J : ℝ → ℝ} {probeSeq : ℕ → ℝ → ℝ}
variable {defect : ℕ → ℕ → ℝ}

open Sample

theorem poly_dominated : ∃ j : ℕ, ∀ n : ℕ, 1 ≤ n →
    (n:ℝ)^2 ≤ 2^(j*logSize n) := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨j,hj⟩ := exists_nat_ge (2 / log 2)
  refine ⟨j,fun n hn => ?_⟩
  have hn₀ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn' : 0 < (n:ℝ) := zero_lt_one.trans_le hn₀
  have hx : log n ≤ (logSize n:ℝ) :=
    (le_add_of_nonneg_left zero_le_one).trans
      ((le_self_pow₀ (le_add_of_nonneg_right (log_nonneg hn₀)) (by decide : 4 ≠ 0)).trans
        (Nat.le_ceil _))
  have h₂ := mul_le_mul (div_le_iff₀ hl |>.mp hj) hx (log_nonneg hn₀)
    (mul_nonneg (Nat.cast_nonneg _) hl.le)
  have ha := exp_le_exp.mpr h₂
  rw [show (j:ℝ)*log 2*logSize n = (j*logSize n:ℕ)*log 2 by push_cast; ring,exp_nat_mul,
    exp_log (by norm_num : (0:ℝ) < 2),two_mul,exp_add,exp_log hn',← sq] at ha
  exact ha

theorem Fast.grow {x₀ w₀ : ℕ → ℝ} (hx : Fast logSize x₀)
    (hp : ∀ n, 0 ≤ x₀ n) (hw : ∀ n : ℕ, 1 ≤ n → w₀ n ∈ Icc 0 ((n:ℝ)^2)) :
    Fast logSize (fun n => w₀ n * x₀ n) := by
  obtain ⟨j,hj⟩ := poly_dominated
  intro k hk
  refine squeeze_zero' ?_ ?_ (hx (k+j) (by omega))
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact mul_nonneg (by positivity) (mul_nonneg (hw n hn).1 (hp n))
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Nat.add_mul,pow_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((hw n hn).2.trans (hj n hn)) (by positivity)) (hp n)

theorem fast_cost {x₀ : ℕ → ℝ} (hx : Fast logSize x₀) (hp : ∀ n, 0 ≤ x₀ n) :
    Fast logSize (fun n => cost n (x₀ n)) := by
  have hs := slope_pos
  have h₁ := (fast_root (mul_pos hs (by norm_num : (0:ℝ) < 8))).scale
    (Sample.slope⁻¹ * (2 * exp (1/2)))
  have h₂ := fast_root (by norm_num : (0:ℝ) < 5)
  have h₃ := (h₁.add h₂).grow (w₀ := fun n => √(n:ℝ)*n)
    (by intro n; positivity) (by
      intro n hn
      have he : (1:ℝ) ≤ n := by exact_mod_cast hn
      refine ⟨by positivity,?_⟩
      rw [sq]
      exact mul_le_mul_of_nonneg_right (show √(n:ℝ) ≤ (n:ℝ) by
        nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]) (by positivity))
  have h₄ := hx.grow hp (w₀ := fun n => (n:ℝ)^2) (fun _ _ => ⟨sq_nonneg _,le_rfl⟩)
  convert h₃.add h₄ using 1
  funext n
  simp only [Sample.cost,neg_mul,mul_assoc]
  ring

theorem fast_sign (hk : 0 < k₁) :
    Tendsto (fun n => (2:ℝ)^(3*(k₁*logSize n)) *
      signCost (2 * (2*k₁*logSize n : ℕ))) atTop (𝓝 0) := by
  have hc : exp 1 > 2 := by
    have h₀ := add_one_lt_exp (by norm_num : (1:ℝ) ≠ 0)
    linarith
  have hq : (2:ℝ)^3 * exp (-4) < 1 := by
    rw [exp_neg,← div_eq_mul_inv,div_lt_one (exp_pos _)]
    have h₁ := pow_lt_pow_left₀ hc (by norm_num) (by decide : 4 ≠ 0)
    rw [← exp_nat_mul] at h₁
    norm_num at h₁
    linarith
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq).comp
    (growth logSize_grows hk)).const_mul (512 * (2 * exp (1/2)))
  rw [mul_zero] at ht
  refine ht.congr fun n => ?_
  simp only [signCost,Function.comp_apply,mul_pow,← exp_nat_mul,pow_mul]
  push_cast
  ring_nf

end Continuation.Fluctuation.Restart
end FengWangKac.Boltzmann
