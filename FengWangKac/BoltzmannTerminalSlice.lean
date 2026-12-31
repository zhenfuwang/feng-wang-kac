import FengWangKac.BoltzmannTerminalApproximation
import FengWangKac.BoltzmannHSUqPositive
import FengWangKac.BoltzmannHSLnThermal
import FengWangKac.BoltzmannHSUdClassical

/-! # Frozen smooth references at every positive time of a viscosity limit -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Terminal
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}

open Viscosity Partial Partial.Smoothing
variable {P : Scheme b γ f} {times : ℕ → ℝ}

theorem common_interval (h : P.Limit φ u) (hT : 0 < T) :
    ∃ a d, (∀ t ∈ Icc 0 T, Base (version P φ t) a d) ∧
      ∀ t ∈ Icc 0 T, ∀ n v, d ≤ relativeProfile a (P.path n t) v := by
  obtain ⟨c,hc,A,hA,hl⟩ := scheme_floor P hT.le
  let a := 1/(2*A)
  have ha : 0 < a := by unfold a; positivity
  let d := c / thermalScale a
  have hd := div_pos hc (thermalScale_pos ha)
  have he {g : Velocity → ℝ} {v : Velocity} (hv : bell c A v ≤ g v) :
      d ≤ relativeProfile a g v := by
    refine (le_div_iff₀ ((thermal_density ha 0).pos v)).mpr (le_trans (le_of_eq ?_) hv)
    rw [thermal,sub_zero,bell,bell,show 1/(2*a) = A by unfold a; field_simp]
    unfold d
    field_simp [(thermalScale_pos ha).ne']
  refine ⟨a,d,fun t ht => ⟨version_density h ht.1,ha,hd,fun v => he ?_,
    ((version_limit h).relative ht.1 ha 0).1⟩,
    fun t ht n v => he (hl n t ht v)⟩
  refine (le_ciInf ?_).trans (le_max_right _ _)
  exact fun n => hl n _ ⟨le_min (Nat.cast_nonneg n) (le_max_right _ _),
    (min_le_right _ _).trans (max_le ht.2 hT.le)⟩ v

theorem common_base (h : P.Limit φ u) (hT : 0 < T) :
    ∃ a d, (∀ t ∈ Icc 0 T, Base (version P φ t) a d) ∧
      ∀ n v, d ≤ relativeProfile a (P.path n T) v := by
  obtain ⟨a,d,hu,hp⟩ := common_interval h hT
  exact ⟨a,d,hu,hp T (right_mem_Icc.mpr hT.le)⟩

theorem reference (h : P.Limit φ u) (hT : 0 < T) (hε : 0 < ε) :
    ∃ a d g m L, (∀ t ∈ Icc 0 T, Base (version P φ t) a d) ∧
      RegularSlice g a m L ∧ charge (version P φ T) g < ε := by
  obtain ⟨a,d,hb,hl⟩ := common_base h hT
  have hs (j : ℕ) : ContDiff ℝ 2 (P.path (φ j) T) := by
    obtain ⟨_,_,_,_,hk,_⟩ := P.angular (φ j)
    obtain ⟨_,_,_,_,_,hu⟩ := P.regular (φ j) T hT.le
    exact (Appendix.ClassicalUpgrade.Third.spatial hu (P.kinetic _) hk ⟨hT,le_refl _⟩).1
  obtain ⟨g,m,L,hg,hc⟩ := approximation (hb T (right_mem_Icc.mpr hT.le)) hs
    (fun n => hl (φ n)) ((version_limit h).pointwise T hT.le) hε
  exact ⟨a,d,g,m,L,hb,hg,hc⟩

end Continuation.Terminal
end FengWangKac.Boltzmann
