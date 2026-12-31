import FengWangKac.BoltzmannHSUaiTest
import FengWangKac.BoltzmannHSUaaDual

/-! # Recovering velocity powers from cubic dual tests -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace

namespace FengWangKac.Boltzmann.Continuation.Viscosity.FluxSpace
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {I α Q₀ q p x y z F G r₀ : ℝ}
variable {X : Spin}
variable {P : Spin × Velocity → ℝ}
open Fisher.Temporal.Dual

open Metric

def CubicTests (f : Velocity → ℝ) (α K : ℝ) :=
  ∀ g, Admissible g → Expected volume (fun v => f v * g v ^ (2-α)) K

def powerIndex (α : ℝ) := 3/(1+α)

theorem powerIndex_pos (hα : 0 < α) : 0 < powerIndex α := by unfold powerIndex; positivity

theorem powerIndex_mul (hα : 0 < α) : (1+α)/3 * powerIndex α = 1 := by
  unfold powerIndex
  field_simp

theorem scale_cube (hα : 0 < α) (hK : 0 ≤ K) (h : CubicTests f α K)
    (hg : Measurable g) (hn : ∀ v, 0 ≤ g v) (hi : Integrable (fun v => g v^3))
    (he : ∀ v, f v * g v^(2-α) = g v^3) :
    (∫ v, g v^3) ≤ K ^ powerIndex α := by
  let P := ∫ v, g v ^ 3
  have hp : 0 ≤ P := integral_nonneg fun v => pow_nonneg (hn _) _
  rcases hp.eq_or_lt with hp|hp
  · exact hp.ge.trans (Real.rpow_nonneg hK _)
  let R := P ^ (-(1:ℝ)/3)
  have ha : 0 < R := by unfold R; positivity
  have hh : Expected volume (fun v => (R * g v)^3) 1 := by
    simp only [mul_pow]
    refine ⟨hi.const_mul _,?_⟩
    rw [integral_const_mul]
    change R^3 * P ≤ 1
    unfold R
    rw [← Real.rpow_mul_natCast hp.le,show (-(1:ℝ)/3)*(↑(3:ℕ):ℝ) = -1 by norm_num,
      Real.rpow_neg_one,inv_mul_cancel₀ hp.ne']
  have hb := (h (fun v => R*g v) ⟨measurable_const.mul hg,
    fun v => mul_nonneg ha.le (hn _),hh⟩).le
  have htest (v : Velocity) : f v*(R*g v)^(2-α) = R^(2-α)*g v^3 := by
    rw [Real.mul_rpow ha.le (hn v),mul_left_comm,he]
  simp only [htest] at hb
  rw [integral_const_mul] at hb
  change R^(2-α) * P ≤ K at hb
  have h₁ : P^((1+α)/3) ≤ K := by
    rw [show (1+α)/3 = (-(1:ℝ)/3)*(2-α)+1 by ring,
      Real.rpow_add hp,Real.rpow_one,Real.rpow_mul hp.le]
    exact hb
  have h₂ := Real.rpow_le_rpow (by positivity) h₁ (powerIndex_pos hα).le
  rwa [← Real.rpow_mul hp.le,powerIndex_mul hα,Real.rpow_one] at h₂

def clip (f : Velocity → ℝ) (n : ℕ) :=
  (closedBall (0:Velocity) (n:ℝ) ∩ {v | f v ≤ n}).indicator f

theorem clip_integrable (hm : Measurable f) (hn : ∀ v, 0 ≤ f v) (n : ℕ) :
    Integrable (fun v => clip f n v ^ 3) := by
  have ht : Measurable (clip f n) :=
    hm.indicator (measurableSet_closedBall.inter (measurableSet_le hm measurable_const))
  have hi : Integrable ((closedBall (0:Velocity) (n:ℝ)).indicator (fun _ => (n:ℝ)^3)) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
  refine hi.mono' (ht.pow_const _).aestronglyMeasurable (ae_of_all _ fun v => ?_)
  have h₀ : 0 ≤ clip f n v := indicator_nonneg (fun v _ => hn v) v
  rw [Real.norm_of_nonneg (pow_nonneg h₀ _),clip]
  by_cases hv : v ∈ closedBall (0:Velocity) (n:ℝ)
  · rw [indicator_of_mem hv]
    by_cases ha : f v ≤ n
    · rw [indicator_of_mem (show v ∈ closedBall (0:Velocity) (n:ℝ) ∩ {v | f v ≤ n} from ⟨hv,ha⟩)]
      exact pow_le_pow_left₀ (hn _) ha _
    rw [indicator_of_notMem (fun h => ha h.2)]
    simp only [zero_pow (by decide : 3 ≠ 0)]
    positivity
  rw [indicator_of_notMem hv,indicator_of_notMem (fun h => hv h.1)]
  simp

theorem power_from_tests (hm : Measurable f) (hn : ∀ v, 0 ≤ f v)
    (hα : α ∈ Ioo (0:ℝ) 1) (hK : 0 ≤ K) (h : CubicTests f α K) :
    Expected volume (fun v => f v ^ powerIndex α) (K ^ powerIndex α) := by
  let g (v : Velocity) := f v ^ ((1+α)⁻¹)
  have hg : Measurable g := hm.pow_const _
  have hgn (v) : 0 ≤ g v := Real.rpow_nonneg (hn _) _
  have hs (v) : g v ^ 3 = f v ^ powerIndex α := by
    unfold g
    rw [← Real.rpow_mul_natCast (hn _)]
    congr 1
    unfold powerIndex
    push_cast
    ring
  have hc (n : ℕ) (v : Velocity) : 0 ≤ clip g n v :=
    indicator_nonneg (fun v _ => hgn v) v
  refine expected_limit (V := fun n v => clip g n v ^ 3)
    (fun n => ⟨clip_integrable hg hgn n,
      scale_cube hα.1 hK h ?_ (hc n) (clip_integrable hg hgn n) ?_⟩)
    (fun n v => pow_nonneg (hc n v) _) ?_
  · exact hg.indicator (measurableSet_closedBall.inter (measurableSet_le hg measurable_const))
  · intro v
    by_cases hv : v ∈ closedBall (0:Velocity) (n:ℝ) ∩ {v | g v ≤ n}
    · rw [clip,indicator_of_mem hv,hs]
      rcases (hn v).eq_or_lt with he|he
      · rw [← he,zero_mul,Real.zero_rpow (powerIndex_pos hα.1).ne']
      unfold g
      rw [← Real.rpow_mul he.le]
      have h₁ : 0 < 1+α := by linarith [hα.1]
      rw [show powerIndex α = 1 + (1+α)⁻¹*(2-α) by
        unfold powerIndex; field_simp; ring,Real.rpow_add he,Real.rpow_one]
    rw [clip,indicator_of_notMem hv,Real.zero_rpow (show 2-α ≠ 0 by linarith [hα.2]),mul_zero]
    norm_num
  filter_upwards with v
  obtain ⟨n,hn'⟩ := exists_nat_ge (max ‖v‖ (g v))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop n] with m hnm
  obtain ⟨ha,hb⟩ := max_le_iff.mp (hn'.trans (Nat.cast_le.mpr hnm))
  have hv : v ∈ closedBall (0:Velocity) (m:ℝ) := mem_closedBall.mpr (by simpa)
  rw [clip,indicator_of_mem (show v ∈ closedBall (0:Velocity) (m:ℝ) ∩ {v | g v ≤ m} from ⟨hv,hb⟩),
    hs]

end FengWangKac.Boltzmann.Continuation.Viscosity.FluxSpace
