import FengWangKac.BoltzmannDynamicRepresentative

/-! # Transport of the exact identity and its violation to the global solution -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Packets.Dynamic
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J J' : ℝ → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}

variable {H' : ℝ → ℝ}

theorem primitive_eq (hh : EqOn H H' (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    (∫ r in (0:ℝ)..t, H r) = ∫ r in (0:ℝ)..t, H' r := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.1]
  exact hh.mono (Icc_subset_Icc le_rfl ht.2)

theorem int_congr (hj : EqOn J J' (Icc 0 T)) (ht : t ∈ Icc 0 T)
    (hi : IntervalIntegrable J volume 0 t) : IntervalIntegrable J' volume 0 t := by
  refine (intervalIntegrable_congr ?_).mp hi
  rw [uIoc_of_le ht.1]
  exact hj.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2))

theorem Exact.congr (h : Exact n T H J) (ht : 0 ≤ T) (hh : EqOn H H' (Icc 0 T))
    (hj : EqOn J J' (Icc 0 T)) : Exact n T H' J' := by
  have hi (s) (hs : s ∈ Icc 0 T) := int_congr hj hs (h.1.integrable s hs)
  have he (s) (hs : s ∈ Icc 0 T) : (∫ r in (0:ℝ)..s, J' r) = H' s - H' 0 := by
    rw [← primitive_eq hj hs,h.2 s hs,hh hs,hh (left_mem_Icc.mpr ht)]
  refine ⟨balance_of_rate (J' := J') (h.1.continuous.congr hh.symm) ?_ ?_ hi
    (fun s hs => ⟨hi s hs,he s hs⟩) (by simp),he⟩
  · exact fun r hr => (h.1.nonneg r hr).trans_eq (hh hr)
  exact (hh (left_mem_Icc.mpr ht)).symm.trans_le h.1.initial

theorem Violation.congr (h : Violation n t C H J) (ht : t ≤ T) (hh : EqOn H H' (Icc 0 T))
    (hj : EqOn J J' (Icc 0 T)) : Violation n t C H' J' := by
  obtain ⟨s,hs,hm,hi,hb⟩ := h
  have hs' : s ∈ Icc 0 T := ⟨hs.1.le,hs.2.trans ht⟩
  refine ⟨s,hs,?_,int_congr hj hs' hi,?_⟩
  · intro r hr
    exact (hh (Icc_subset_Icc le_rfl ht hr)).symm.trans_le ((hm hr).trans_eq (hh hs'))
  rwa [← primitive_eq hh hs',← primitive_eq hj hs']

def GlobalViolation (h : GaussianCurve u T c C a A) (hw : W.pair.Bounded K)
    (q : ℝ → Velocity → ℝ) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∃ times : ℕ → ℝ, Tendsto times atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, times n ∈ Ioc 0 T ∧ times n ≤ (n:ℝ)^((-5:ℝ)/6) ∧
      ∀ hn : 2 ≤ n, ∀ k : Fin n, let X := branch h hn hw
        Exact n T (scaleAlong X q) (termAlong W X q k) ∧
        Violation n (times n) (cubic d n) (scaleAlong X q) (termAlong W X q k)

theorem MatchedViolation.global {h : GaussianCurve u T c C a A} {hw : W.pair.Bounded K}
    (hm : MatchedViolation h hw) (hq : ∀ t ∈ Icc 0 T, PositiveDensity (q t))
    (he : ∀ t ∈ Icc 0 T, velocityLaw (u t) = velocityLaw (q t)) :
    GlobalViolation h hw q := by
  obtain ⟨d,hd,times,htop,hy⟩ := hm
  refine ⟨d,hd,times,htop,?_⟩
  filter_upwards [hy] with n hn
  refine ⟨hn.1,hn.2.1,fun hn' k => ?_⟩
  have hx := hn.2.2 hn' k
  have hp := along_congr h.density hq he W (branch h hn' hw) k
  exact ⟨hx.1.congr h.time hp.1 hp.2,hx.2.congr hn.1.2 hp.1 hp.2⟩

end Packets.Dynamic

end FengWangKac.Boltzmann
