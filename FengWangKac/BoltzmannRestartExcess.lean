import FengWangKac.BoltzmannRestartIteration

/-! # A one-sided remainder for the centered collision statistic -/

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

/-- Only the positive tail of the signed centered statistic is charged. -/
def spike (W : Rate) (f : Velocity → ℝ) (R : ℝ) (V : Configuration n) :=
  max (stat n (centered W f) V - R) 0 * tensorDensity f V

def spill (W : Rate) (n : ℕ) (f : Velocity → ℝ) (R : ℝ) :=
  ∫ V : Configuration n, spike W f R V

theorem spill_nonneg (W : Rate) (n : ℕ) (hg : PositiveDensity g) (R : ℝ) :
    0 ≤ spill W n g R :=
  integral_nonneg (fun V => mul_nonneg (le_max_right _ _) (tensorDensity_pos hg.pos V).le)

theorem spike_int (h : P.Limit φ u) (ht : 0 ≤ t) (hp : PositiveDensity (u t))
    (hn : 2 ≤ n) (R : ℝ) :
    Integrable (spike (n := n) (full b γ) (u t) R) := by
  have h₁ := master_int (pair_finite h ht) hp n
  have h₂ := L1.integrable_coeFn (tensorSlope n (u t) (Viscosity.flux b γ (u t)))
  have h₃ := (tensorDensity_integrable (N := n) hp.integrable).const_mul R
  refine (((h₁.sub h₂).sub h₃).sup (integrable_zero _ _ _)).congr ?_
  filter_upwards [tensor_derivative_eq h ht hp n] with V hv
  simp only [Pi.sup_apply,Pi.sub_apply,hv,spike,master_excess _ hp,
    stat_centered _ _ hn]
  rw [max_mul_of_nonneg _ _ (tensorDensity_pos hp.pos V).le,zero_mul]
  congr 1
  ring

theorem one_sided (h : P.Limit φ u) (ht : 0 ≤ t) (hp : PositiveDensity (u t))
    (hn : 2 ≤ n) (hx : Subunit x) (R : ℝ) :
    (∫ V, x V * master (full b γ) (tensorDensity (u t)) V) -
      pairingL1 x (tensorSlope n (u t) (Viscosity.flux b γ (u t))) ≤
        R * pairingL1 x (tensorClass n (u t)) + spill (full b γ) n (u t) R := by
  have h₁ := (master_int (pair_finite h ht) hp n).bdd_mul'
    (Lp.aestronglyMeasurable x) hx.bound
  have h₂ := hx.paired (L1.integrable_coeFn (tensorSlope n (u t) (Viscosity.flux b γ (u t))))
  have h₃ := (hx.paired (L1.integrable_coeFn (tensorClass n (u t)))).const_mul R
  have h₄ := spike_int h ht hp hn R
  rw [pairingL1,pairingL1,spill,← integral_sub h₁ h₂,← integral_const_mul,← integral_add h₃ h₄]
  refine integral_mono_ae (h₁.sub h₂) (h₃.add h₄) ?_
  filter_upwards [tensor_derivative_eq h ht hp n,tensorClass_eq hp.integrable n,hx]
    with V hv hw hz
  simp only [hv,hw,spike,master_excess _ hp]
  rw [← sub_le_iff_le_add']
  have hh := (mul_le_mul_of_nonneg_right
    (le_max_left (stat n (centered (full b γ) (u t)) V - R) 0) hz.1).trans
    (mul_le_of_le_one_right (le_max_right _ _) hz.2)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hh (tensorDensity_pos hp.pos V).le)
  rw [stat_centered _ _ hn]
  ring

theorem lower_derivative (h : P.Limit φ u) (ht : t ∈ Ioo 0 T) (hp : PositiveDensity (u t))
    (hn : 2 ≤ n) (hw : W.pair.Bounded L) (B₀ : Fluctuation.Terminal n) (R : ℝ) :
    -deriv (probe B₀ hn hw u T) t ≤ R * probe B₀ hn hw u T t +
      (spill (full b γ) n (u t) R + n * (discrepancy (full b γ) W (u t) / 2)) := by
  let z := backward B₀ hn hw T t
  have hz := backward_subunit B₀ hn hw ht.2.le
  rw [(probe_tangent B₀ hn hw h ht hp).deriv,← sub_eq_add_neg,neg_sub,← add_assoc]
  have he := one_sided h ht.1.le hp hn hz R
  have hg := tested_master_gap (pair_finite h ht.1.le) (pairIntegrable_of_bounded hw hp.integrable)
    hp hn hz
  refine (le_of_eq ?_).trans (add_le_add he ((neg_le_abs _).trans hg))
  ring

end Continuation.Fluctuation.Restart
end FengWangKac.Boltzmann
