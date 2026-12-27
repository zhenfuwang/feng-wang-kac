import FengWangKac.SharpDifferenceJet

/-! # Removing the density from a weighted fourth moment -/

noncomputable section
open MeasureTheory Real Finset Metric
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Difference
open Higher HigherBernstein Bernstein Common

variable {l L G H c Q A B C h η : ℝ} {q m n : ℕ}
  {u s f g : Velocity → ℝ} {φ : Velocity → Velocity} {v w z : Velocity}

variable {j k : ℕ} {U V : Sample l L G H c Q → Velocity → ℝ}

def weighted (j : ℕ) (U : Sample l L G H c Q → Velocity → ℝ)
    (x : Sample l L G H c Q) (v : Velocity) :=
  root x.sum 1 v * (x.now.h^j * U x v)

theorem weighted_fourth (hU : Sample.family l L G H c Q j (fun y => U y.1 y.2)) :
    ∃ A > (0:ℝ), ∀ x, L4 (weighted j U x) A := by
  obtain ⟨A,hA,ha⟩ := hU 4 (by norm_num)
  refine ⟨A,hA,fun x => ?_⟩
  have he (v : Velocity) : ‖weighted j U x v‖^4 = |x.now.h^j * U x v|^(4:ℝ) * x.sum v := by
    rw [weighted,norm_mul,Real.norm_eq_abs,abs_of_pos (root_pos _ _ _),mul_pow,
      root_fourth x.positive,Real.norm_eq_abs,mul_comm,Real.rpow_ofNat]
  simp only [L4,he]
  exact ⟨(ha x).int,(ha x).bound⟩

def adjusted (U : Sample l L G H c Q → Velocity → ℝ) (i : Fin 3)
    (x : Sample l L G H c Q) (v : Velocity) :=
  (1/4) * (partialD [i] (logDensity x.sum) v * U x v) + partialD [i] (U x) v

theorem Jet.adjusted_family (hu : Jet j U) (hl : 0 < l) (hL : 0 < L) (hc : 0 < c)
    (hQ : 0 < Q) (i : Fin 3) :
    Sample.family l L G H c Q (j+1) (fun y => adjusted U i y.1 y.2) := by
  have ht := Sample.calculus l L G H c Q
  have hd := ht.mul (Sample.logarithm hl hL G H hc hQ [i] (by simp)) hu.val
  apply ht.add _ (hu.der i)
  exact shrink (ht.weaken (by simp [Nat.add_comm]) hd) (by norm_num : |(1:ℝ)/4| ≤ 1)

theorem Jet.weighted_deriv (hu : Jet j U) (i : Fin 3) (x : Sample l L G H c Q) :
    partialD [i] (weighted (j+1) U x) = weighted (j+1) (adjusted U i) x := by
  have hr := (root_smooth x.sum_smooth x.positive 1).differentiable (by simp)
  have hd := (hu.reg x).differentiable (by simp)
  have hk : Differentiable ℝ (fun _ : Velocity => x.now.h^(j+1)) := by fun_prop
  have he (v : Velocity) : D (basis i) (fun _ => x.now.h^(j+1)) v = 0 := by simp [D]
  have ht := root_deriv x.sum_smooth x.positive 1 i
  simp only [HigherBernstein.cons,nil] at ht
  funext v
  unfold weighted adjusted
  rw [HigherBernstein.cons,nil,D_mul hr (hk.fun_mul hd),ht,
    D_mul hk hd,he]
  simp only [HigherBernstein.cons,nil,Nat.cast_one]
  ring

theorem Jet.sup (hu : Jet j U) (hl : 0 < l) (hL : 0 < L) (hc : 0 < c) (hQ : 0 < Q) :
    ∃ C > (0:ℝ), ∀ x v, |weighted (j+1) U x v| ≤ C := by
  obtain ⟨A,_,ha⟩ := weighted_fourth (U := U)
    ((Sample.calculus l L G H c Q).weaken (Nat.le_succ j) hu.val)
  choose R _ hR using fun i => weighted_fourth (U := adjusted U i)
    (hu.adjusted_family hl hL hc hQ i)
  obtain ⟨C,hC,hc'⟩ := fourth_sup A R
  refine ⟨C,hC,fun x => hc' _ ?_ (ha x) (fun i => ?_)⟩
  · exact ((root_smooth x.sum_smooth x.positive 1).mul
      (contDiff_const.mul (hu.reg x))).of_le (by simp)
  rw [hu.weighted_deriv]
  exact hR i x

end FengWangKac.Sharp.Difference
