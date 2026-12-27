import FengWangKac.BoltzmannStaticChargeRow

/-! # A jump through the selected directions doubles the likelihood -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Packets.Static
open JointEntropyPair Sharp Sharp.Rosenthal Sums Matching

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ l D c C a A L B K M R α r s t d δ ε : ℝ}
variable {f g : Velocity → ℝ} {μ : Measure Velocity} {H P Q : Set Velocity}
variable {V : Configuration n} {S U : Set (Configuration n)} {F G : Configuration n → ℝ}
variable {p : Pair} {E : Set Pair} {J : Pair → ℝ} {σ : Direction} {x : Attempt n}

theorem output_marks (hr : Remote H E) (hs : Matching.Symmetric E)
    (h : i ≠ j) (hp : outgoing (extract i j V) σ ∈ E) :
    collide i j V σ ∈ two H n := by
  rw [← extract_collide h] at hp
  let Y := collide i j V σ
  change (Y i,Y j) ∈ E at hp
  refine ⟨i,j,h,?_,?_⟩
  · by_contra hn
    exact hr (Y i) hn (Y i) (Y j) (by simp) hp
  by_contra hn
  exact hr (Y j) hn (Y j) (Y i) (by simp) (hs _ _ hp)

theorem chargeRow_gain (hw : W.pair.Bounded L) (hh : MeasurableSet H)
    (hr : Remote H E) (hs : Matching.Symmetric E) (hc : Creates W H P Q E R a)
    (h : i ≠ j) (hv : V ∈ inputs K H P Q i j) :
    a*log 2 ≤ chargeRow W K H i j V := by
  obtain ⟨hi,hj,_,hm⟩ := inputs_mem hv
  have hn : V ∉ two H n := fun ht => hm (two_subset H n ht)
  obtain ⟨S,hS,ha,hhit⟩ := hc.hit (V i) hi (V j) hj
  have hp := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  refine (mul_le_mul_of_nonneg_right ha hp).trans ?_
  rw [← integral_mul_const]
  refine le_trans (le_of_eq ?_) (setIntegral_le_integral (s := S)
    (charge_integrable hw hh K i j V) (ae_of_all _ fun _ =>
      mul_nonneg (W.nonneg _) (charge_nonneg K hn _)))
  refine setIntegral_congr_fun hS fun σ hσ => ?_
  have he : outgoing (extract i j V) σ ∈ E := by
    simpa [extract] using hhit σ hσ 0 0 (by simp) (by simp)
  rw [charge_gain hv (output_marks hr hs h he)]
  rfl

theorem chargeRow_lower (hw : W.pair.Bounded L) (hh : MeasurableSet H)
    (hr : Remote H E) (hs : Matching.Symmetric E) (hc : Creates W H P Q E R a)
    (h : i ≠ j) (K : ℝ) (V : Configuration n) :
    (inputs K H P Q i j).indicator (fun _ => a*log 2) V -
      (two H n).indicator (fun _ => L*(2*log 2)) V ≤ chargeRow W K H i j V := by
  by_cases hv : V ∈ inputs K H P Q i j
  · have hn : V ∉ two H n := fun ht => (inputs_mem hv).2.2.2 (two_subset H n ht)
    rw [indicator_of_mem hv,indicator_of_notMem hn,sub_zero]
    exact chargeRow_gain hw hh hr hs hc h hv
  rw [indicator_of_notMem hv]
  by_cases ht : V ∈ two H n
  · rw [indicator_of_mem ht,zero_sub]
    exact chargeRow_floor hw hh K i j V
  rw [indicator_of_notMem ht,sub_zero]
  exact chargeRow_nonneg W K i j ht

end Packets.Static

end FengWangKac.Boltzmann
