import FengWangKac.BoltzmannCapMassShift

/-! # Linear shell mass at a maximizing center -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace CapMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}

def shell (x : Velocity) (r s : ℝ) := {v : Velocity | |‖v-x‖-r| ≤ s}

theorem shell_meas (x : Velocity) (r s : ℝ) : MeasurableSet (shell x r s) :=
  measurableSet_le (by fun_prop) measurable_const

theorem shell_indicator (hr : 0 < r) (hs : 0 < s) (hsr : s ≤ r/2)
    (x v : Velocity) :
    (shell x r s).indicator (fun _ => r*s) v ≤
      (∑ i, change r s i (v-x)) + (closedBall x (2*r)).indicator (fun _ => 1536*s^2) v := by
  by_cases hv : v ∈ closedBall x (2*r)
  · rw [indicator_of_mem hv,show (∑ i, change r s i (v-x)) + 1536*s^2 =
        ∑ i, (change r s i (v-x)+512*s^2) by
          rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
            nsmul_eq_mul,Nat.cast_ofNat]; ring]
    by_cases he : v ∈ shell x r s
    · rw [indicator_of_mem he]
      obtain ⟨i,hi⟩ := through_shell hr hs.le hsr (z := v-x) he
      exact hi.trans (Finset.single_le_sum (f := fun j => change r s j (v-x)+512*s^2)
        (fun j _ => change_bound hr s j _) (Finset.mem_univ i))
    rw [indicator_of_notMem he]
    exact Finset.sum_nonneg fun i _ => change_bound hr s i _
  have hn := lt_of_not_ge (show ¬ ‖v-x‖ ≤ 2*r by simpa [mem_closedBall,dist_eq_norm] using hv)
  have he : v ∉ shell x r s := fun h => by
    have : ‖v-x‖-r ≤ s := (abs_le.mp h).2
    linarith
  rw [indicator_of_notMem he,indicator_of_notMem hv,add_zero]
  apply Finset.sum_nonneg
  intro i _
  rw [change,cap_zero hr (show r ≤ ‖v-x‖ by linarith),mul_zero,sub_zero]
  exact mul_nonneg (sq_nonneg _) (add_nonneg (cap_mem _ _).1 (cap_mem _ _).1)

theorem change_int (hf : Density f) (hr : 0 < r) (hx : AtPeak f r x) (s : ℝ) (i : Fin 3) :
    Expected volume (fun v => change r s i (v-x)*f v) 0 := by
  have hi := (probe_cap hr).int hf
  have he : (fun v => change r s i (v-x)*f v) =
      (fun v => r^2*((cap r (v-(x-step s i))*f v+cap r (v-(x+step s i))*f v)-
        2*(cap r (v-x)*f v))) := by
    funext v
    rw [change,show v-(x-step s i) = v-x+step s i by abel,
      show v-(x+step s i) = v-x-step s i by abel]
    ring
  rw [he]
  refine ⟨(((hi _).add (hi _)).sub ((hi _).const_mul _)).const_mul _,?_⟩
  rw [integral_const_mul,integral_sub ((hi _).add'' (hi _)) ((hi _).const_mul _),
    integral_add (hi _) (hi _),integral_const_mul]
  apply mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
  have hl := hx (x-step s i)
  have hu := hx (x+step s i)
  unfold sample at hl hu
  linarith

theorem shell_mass (hf : Density f) (hr : 0 < r) (hx : AtPeak f r x)
    (hs : 0 < s) (hsr : s ≤ r/2) :
    (∫ v in shell x r s, f v) ≤ 1572864*(s/r)*sample (cap r) f x := by
  have hi := change_int hf hr hx s
  have hj := hf.integrable.indicator (shell_meas x r s)
  have hk := hf.integrable.indicator (show MeasurableSet (closedBall x (2*r)) from
    measurableSet_closedBall)
  have hh := Expected.sum (u := fun i v => change r s i (v-x)*f v) (b := fun _ => 0)
    Finset.univ fun i _ => hi i
  rw [Finset.sum_const_zero] at hh
  have h := integral_mono (hj.const_mul (r*s)) (hh.integrable.add'' (hk.const_mul (1536*s^2)))
    (fun v => by
      have he := mul_le_mul_of_nonneg_right (shell_indicator hr hs hsr x v) (hf.nonneg v)
      have e (a : ℝ) (E : Set Velocity) : E.indicator (fun _ => a) v * f v =
          a * E.indicator f v := by by_cases hv : v ∈ E <;> simp [hv]
      rwa [add_mul,Finset.sum_mul,e,e] at he)
  rw [integral_const_mul,integral_indicator (shell_meas _ _ _),
    integral_add hh.integrable (hk.const_mul _),integral_const_mul,
    integral_indicator measurableSet_closedBall] at h
  have hn := hh.le
  apply le_of_mul_le_mul_left _ (show 0 < r*s by positivity)
  refine h.trans ?_
  have he := mul_le_mul_of_nonneg_left (cap_cover hf hr (L := 2) (by norm_num) hx x)
    (show 0 ≤ 1536*s^2 by positivity)
  rw [show r*s*(1572864*(s/r)*sample (cap r) f x) =
      1536*s^2*(128*(2:ℝ)^3*sample (cap r) f x) by field_simp; ring]
  exact (add_le_of_nonpos_left hn).trans he

end CapMass
end FengWangKac.Boltzmann.Continuation.Viscosity
