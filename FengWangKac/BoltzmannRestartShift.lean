import FengWangKac.BoltzmannRestartSigned
import FengWangKac.BoltzmannRestartExcess

/-! # Comparison on a time interval starting at a positive time -/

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

def shiftGap (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) (s : ℝ) (j : ℕ) (t : ℝ) :=
  discrepancy (full b γ) (approximate b γ j) (u (t+s))

theorem shift_meas (h : P.Limit φ u) (s : ℝ) (j : ℕ) :
    Measurable (shiftGap b γ u s j) :=
  (discrepancy_meas _ _ h.joint).comp (measurable_id.add_const _)

theorem shift_int (h : P.Limit φ u) (hs : 0 ≤ s) (T : ℝ) (j : ℕ) :
    IntegrableOn (shiftGap b γ u s j) (Ioc 0 (T-s)) := by
  refine (integrableOn_const (C := fluxPrice b γ f) measure_Ioc_lt_top.ne).mono'
    (shift_meas h s j).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact gap_bound h (add_nonneg ht.1.le hs) (approximate_le b γ j)

theorem shift_limit (h : P.Limit φ u) (hs : 0 ≤ s) (T : ℝ) :
    Tendsto (fun j => ∫ t in Ioc 0 (T-s), shiftGap b γ u s j t) atTop (𝓝 0) := by
  conv_rhs => rw [← integral_zero (α := ℝ) (μ := volume.restrict (Ioc 0 (T-s))) (G := ℝ)]
  refine tendsto_integral_of_dominated_convergence _
    (fun j => (shift_meas h s j).aestronglyMeasurable)
    (integrableOn_const (C := fluxPrice b γ f) measure_Ioc_lt_top.ne) (fun j => ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact gap_bound h (add_nonneg ht.1.le hs) (approximate_le b γ j)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact gap_zero h (add_nonneg ht.1.le hs)

/-- The nonnegative charge on the reference law. The outer maximum only
specifies an extension outside the time interval of positivity. -/
def price (W : Rate) (u : ℝ → Velocity → ℝ) (s : ℝ) (J : ℝ → ℝ) (r n : ℕ) (t : ℝ) :=
  max (spill W n (u (t+s)) (r * J t)) 0

def totalPrice (W : Rate) (u : ℝ → Velocity → ℝ) (s T : ℝ) (J : ℝ → ℝ) (r n : ℕ) :=
  ∫ t in Ioc 0 (T-s), price W u s J r n t

def totalGap (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) (s T : ℝ) (n j : ℕ) :=
  n * ((∫ t in Ioc 0 (T-s), shiftGap b γ u s j t) / 2)

theorem shifted_chain (h : P.Limit φ u) (hp : ∀ t ≥ 0, PositiveDensity (u t))
    (hs : 0 ≤ s) (hT : s ≤ T) (hn : 2 ≤ n) (B₀ : Fluctuation.Terminal n)
    (j r : ℕ) (hi : IntegrableOn J (Ioc 0 (T-s)))
    (hj : ∀ᵐ y ∂volume.restrict (Ioc 0 (T-s)), 0 ≤ J y)
    (he : IntegrableOn (price (full b γ) u s J r n) (Ioc 0 (T-s))) :
    Chain (fun t => walk P B₀ j u T (t+s)) (accumulated J) (T-s) r
      (totalPrice (full b γ) u s T J r n + totalGap b γ u s T n j) := by
  let hw := approximate_bounded P.base.folded P.soft j
  let Y := price (full b γ) u s J r n
  let G := shiftGap b γ u s j
  let D := fun y => Y y + n * (G y / 2)
  have hg := shift_int h hs T j
  have hd : IntegrableOn D (Ioc 0 (T-s)) :=
    he.add ((Integrable.div_const hg _).const_mul _)
  have ha : accumulated D (T-s) = totalPrice (full b γ) u s T J r n +
      totalGap b γ u s T n j := by
    unfold D accumulated
    rw [integral_add he ((Integrable.div_const hg _).const_mul _),integral_const_mul,integral_div]
    rfl
  have hf (t) (ht : t ∈ Ioo 0 (T-s)) : t+s ∈ Ioo 0 T :=
    ⟨add_pos_of_pos_of_nonneg ht.1 hs,lt_sub_iff_add_lt.mp ht.2⟩
  simp only [walk,dif_pos hn,← ha]
  refine signed_chain ?_ (sub_nonneg.mpr hT) ?_ ?_ hi hj hd ?_ ?_
  · exact (probe_continuous B₀ hn hw h T).comp (continuous_id.add continuous_const).continuousOn
      (fun t ht => ⟨add_nonneg ht.1 hs,le_sub_iff_add_le.mp ht.2⟩)
  · intro t ht
    exact DifferentiableAt.comp (g := probe B₀ hn hw u T) (f := fun x => x+s) t
      (probe_tangent B₀ hn hw h (hf t ht) (hp _ (hf t ht).1.le)).differentiableAt
      (differentiableAt_id.add_const s)
  · intro t ht
    exact probe_nonneg B₀ hn hw (le_sub_iff_add_le.mp ht.2) (hp _ (add_nonneg ht.1 hs))
  · intro t
    exact add_nonneg (le_max_right _ _) (mul_nonneg (by positivity)
      (div_nonneg (discrepancy_nonneg _ _ _) (by positivity)))
  filter_upwards [time_interior (T-s)] with t ht
  rw [deriv_comp_add_const]
  exact (lower_derivative h (hf t ht) (hp _ (hf t ht).1.le) hn hw B₀ _).trans
    (add_le_add le_rfl (add_le_add (le_max_left _ _) le_rfl))

end Continuation.Fluctuation.Restart
end FengWangKac.Boltzmann
