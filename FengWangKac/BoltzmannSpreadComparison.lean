import FengWangKac.BoltzmannSpreadCap

/-! # Comparison on a compact cylinder with a growing quadratic barrier -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Spread
open LongTime Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {z y : Velocity} {U : Frame} {X₀ : Spin} {κ η d₀ ρ : ℝ} {j₀ k₀ : ℕ}

def Force (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) (s R m K : ℝ) :=
  ∀ t, s ≤ t → ∀ v, ‖v‖ < R → ∀ d ∈ Icc 0 m,
    Touch (u t) v d → K < softQ b γ (u t) v

theorem comparison (hu : Regular b γ u) (hb : b.Folded) (hγ : VerySoft γ)
    (hs : 0 < s) (ht : s ≤ T) (hR : 1 ≤ R) (hr : 0 ≤ r) (hk : r ≤ K)
    (hd : ∀ t, HasDerivAt H r t) (hh : ∀ t ∈ Icc s T, H t ∈ Icc 0 m)
    (hi : ∀ v, H s * cap R v ≤ u s v) (hg : Force b γ u s R m K) (v : Velocity) :
    H T * cap R v ≤ u T v := by
  by_contra! he
  have hR' : 0 < R := by linarith
  let P := fun p : ℝ × Velocity => u p.1 p.2 - H p.1 * cap R p.2
  let S := Metric.closedBall (0:Velocity) R
  have hv : v ∈ S := by
    simp only [S,Metric.mem_closedBall,dist_zero_right]
    by_contra! hx
    rw [cap_zero hR' hx.le,mul_zero] at he
    exact he.not_ge ((hu.density (hs.le.trans ht)).pos v).le
  have ch : Continuous H := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hp : ContinuousOn P (Icc s T ×ˢ S) :=
    ((joint hu hb hγ hs ht).mono (fun _ hz => ⟨hz.1,mem_univ _⟩)).sub
      (((ch.comp continuous_fst).mul ((cap_continuous R).comp continuous_snd)).continuousOn)
  obtain ⟨⟨t,w⟩,⟨ht',hw⟩,hmin⟩ := (isCompact_Icc.prod (isCompact_closedBall _ _)).exists_isMinOn
    ⟨(T,v),right_mem_Icc.mpr ht,hv⟩ hp
  have hn : P (t,w) < 0 :=
    lt_of_le_of_lt (hmin (show (T,v) ∈ Icc s T ×ˢ S from ⟨right_mem_Icc.mpr ht,hv⟩))
      (sub_neg.mpr he)
  change t ∈ Icc s T at ht'
  have hst : s < t := ht'.1.lt_of_ne (by
    intro h
    subst t
    exact hn.not_ge (sub_nonneg.mpr (hi w)))
  have hf := hu.density (hs.trans hst).le
  have hm (z : Velocity) : P (t,w) ≤ P (t,z) := by
    by_cases hz : z ∈ S
    · exact hmin (show (t,z) ∈ Icc s T ×ˢ S from ⟨ht',hz⟩)
    simp only [S,Metric.mem_closedBall,dist_zero_right,not_le] at hz
    apply hn.le.trans
    simp only [P,cap_zero hR' hz.le,mul_zero,sub_zero]
    exact (hf.pos z).le
  obtain ⟨hw',hc⟩ := cap_minimum hf hR (hh t ht').1 hn hm
  have hq := hg t ht'.1 w hw' _ (hh t ht') hc
  have hx := left_minimum hst ht'.2
    ((time_derivative hu hb hγ (hs.trans hst) w).sub ((hd t).mul_const (cap R w)))
    (fun x hx => hmin (show (x,w) ∈ Icc s T ×ˢ S from ⟨hx,hw⟩))
  exact hq.not_ge ((sub_nonpos.mp hx).trans ((mul_le_of_le_one_right hr (cap_le _ _)).trans hk))

end Spread

end FengWangKac.Boltzmann
