import FengWangKac.BoltzmannBallVolume
import FengWangKac.SharpLocalRowProduct

/-! # Exponential moment of a ball count centered at one sample -/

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
variable {Z Y : Configuration n → ℝ}
variable {β : Fin n → Fin n → Configuration n → ℝ}
variable {B₀ : ℝ}
open Sums

open Sharp.Rosenthal

theorem measurable_ballCount (ρ : ℝ) (I : Finset (Fin n)) :
    Measurable (fun z : Velocity × Configuration n => ballCount ρ I z.2 z.1) :=
  Finset.measurable_sum _ fun i _ => (closePair_measurable ρ).comp
    (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

theorem ShellDensity.count_integral (h : ShellDensity f a m L) (hr : 0 ≤ ρ)
    (n : ℕ) (v : Velocity) :
    (∫ V, exp (2 * ballCount (2*ρ) Finset.univ V v) ∂law (h.density.law : Measure Velocity) n) ≤
      exp (n*(crowdFactor a L*ρ^3)) := by
  have hh := h.close_exp hr v
  have hp : 0 ≤ (∫ w, exp (2*closePair (2*ρ) (v,w)) ∂(h.density.law : Measure Velocity)) :=
    integral_nonneg fun _ => (exp_pos _).le
  have he := pow_le_pow_left₀ hp hh.le n
  simp only [ballCount,Finset.mul_sum,exp_sum,exp_nat_mul]
  refine le_trans (le_of_eq ?_) he
  exact (integral_fintype_prod_eq_pow (ι := Fin n) (μ := (h.density.law : Measure Velocity))
    (fun w => exp (2*closePair (2*ρ) (v,w)))).trans (by rw [Fintype.card_fin])

theorem ShellDensity.count_exp (h : ShellDensity f a m L) (hr : 0 ≤ ρ) (n : ℕ) :
    let μ := (h.density.law : Measure Velocity)
    Expected (μ.prod (law μ n))
      (fun z => exp (2 * ballCount (2*ρ) Finset.univ z.2 z.1))
      (exp (n*(crowdFactor a L*ρ^3))) := by
  intro μ
  let H (z : Velocity × Configuration n) := exp (2 * ballCount (2*ρ) Finset.univ z.2 z.1)
  have hi : Integrable H (μ.prod (law μ n)) := by
    refine (integrable_const (exp (2*(n:ℝ)))).mono'
      (measurable_const.mul (measurable_ballCount _ _)).exp.aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ballCount_bounds _ _ _ _).2 two_pos.le)
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi]
  refine (integral_mono hi.integral_prod_left (integrable_const _)
    (h.count_integral hr n)).trans_eq ?_
  simp

theorem ShellDensity.rowCount (h : ShellDensity f a m L) (hr : 0 ≤ ρ) (i : Fin n) :
    Expected (law (h.density.law : Measure Velocity) n)
      (fun V => exp (2 * ballCount (2*ρ) Finset.univ V (V i)))
      (exp (2+n*(crowdFactor a L*ρ^3))) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let μ := (h.density.law : Measure Velocity)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Velocity) i
    have he : MeasurePreserving e (law μ (n+1)) (μ.prod (law μ n)) :=
      measurePreserving_piFinSuccAbove (fun _ => μ) i
    have hp := (h.count_exp hr n).scale (exp_pos 2).le
    let g (z : Velocity × Configuration n) :=
      exp 2 * exp (2*ballCount (2*ρ) Finset.univ z.2 z.1)
    have hh : (fun V : Configuration (n+1) => exp (2*ballCount (2*ρ) Finset.univ V (V i))) =
        g ∘ e := by
      funext V
      change _ = exp 2 * exp (2*ballCount (2*ρ) Finset.univ (fun j => V (i.succAbove j)) (V i))
      rw [ballCount,← Finset.add_sum_erase _ _ (Finset.mem_univ i),Fin.univ_succAbove n i,
        Finset.erase_cons,Finset.sum_map]
      have hz : closePair (2*ρ) (V i,V i) = 1 := by
        simp [closePair,speed,relative,hr]
      rw [hz,mul_add,mul_one,exp_add]
      rfl
    rw [hh]
    refine ⟨(he.integrable_comp_emb e.measurableEmbedding).mpr hp.integrable,?_⟩
    refine (he.integral_comp' g).trans_le (hp.le.trans ?_)
    rw [← exp_add,exp_le_exp]
    have hc := crowdFactor_pos h.temperature h.bound_pos
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.le_succ n) (by positivity))

theorem RegularSlice.count_integral (h : RegularSlice f a m L) (hr : 0 ≤ ρ)
    (n : ℕ) (v : Velocity) :
    (∫ V, exp (2 * ballCount (2*ρ) Finset.univ V v) ∂law (h.density.law : Measure Velocity) n) ≤
      exp (n*(crowdFactor a L*ρ^3)) :=
  ShellDensity.count_integral h.shellDensity hr n v

theorem RegularSlice.count_exp (h : RegularSlice f a m L) (hr : 0 ≤ ρ) (n : ℕ) :
    let μ := (h.density.law : Measure Velocity)
    Expected (μ.prod (law μ n))
      (fun z => exp (2 * ballCount (2*ρ) Finset.univ z.2 z.1))
      (exp (n*(crowdFactor a L*ρ^3))) :=
  ShellDensity.count_exp h.shellDensity hr n

theorem RegularSlice.rowCount (h : RegularSlice f a m L) (hr : 0 ≤ ρ) (i : Fin n) :
    Expected (law (h.density.law : Measure Velocity) n)
      (fun V => exp (2 * ballCount (2*ρ) Finset.univ V (V i)))
      (exp (2+n*(crowdFactor a L*ρ^3))) :=
  ShellDensity.rowCount h.shellDensity hr i

end FengWangKac.Boltzmann
