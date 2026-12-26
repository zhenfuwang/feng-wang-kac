import FengWangKac.Localization
import FengWangKac.FiniteTime
import FengWangKac.UniformTime
import FengWangKac.Dissipation

/-!
# Conditional reduction of Theorems 1.3 and 1.5

These statements are about the actual density integrals. They isolate the
analytical inputs that have yet to be derived from the two Landau equations.
The scores may be weak gradients. Only their contribution to dissipation
appears in this reduction.
-/

noncomputable section
open MeasureTheory Real Set

namespace FengWangKac

/-- Data at one particle count. The test field P represents the relative score
of the low-energy branch, and defect is the integrated mean-field error. -/
structure LocalizedFlow (N : ℕ) where
  f : ℝ → Velocity → ℝ
  F : ℝ → Configuration N → ℝ
  ξ : ℝ → ℝ
  P : ℝ → Configuration N → Configuration N
  defect : ℝ → ℝ

namespace LocalizedFlow

variable {N : ℕ} (s : LocalizedFlow N)

def reference (t : ℝ) : Configuration N → ℝ := tensorDensity (s.f t)
def retained : ℝ := cutoffMass s.ξ (s.reference 0)
def low (t : ℝ) := localizedDensity (energyCutoff s.ξ) (s.F t) s.retained
def high (t : ℝ) := localizedDensity (1 - energyCutoff s.ξ) (s.F t) (1 - s.retained)
def fullEntropy (t : ℝ) := normalizedEntropy (s.F t) (s.reference t)
def lowEntropy (t : ℝ) := normalizedEntropy (s.low t) (s.reference t)
def loss (t : ℝ) := dissipation (s.low t) (s.P t)

/-- The hypotheses used by the reduction. The two exponential constants of
the high-energy bound can be weakened so that A ≥ 2 and a ≤ 2. -/
structure Estimates (L A a C c : ℝ) : Prop where
  product_initial : s.F 0 = s.reference 0
  positive : ∀ t, 0 ≤ t → ∀ v, 0 < s.f t v
  mass : ∀ t, 0 ≤ t → (∫ v, s.f t v) = 1
  gaussian : ∀ᵐ v ∂volume, s.f 0 v ≤ L * exp (-‖v‖ ^ 2 / L)
  cutoff_measurable : Measurable s.ξ
  cutoff_range : ∀ r, 0 ≤ r → s.ξ r ∈ Icc (0 : ℝ) 1
  cutoff_one : ∀ r, 0 ≤ r → r ≤ energyThreshold L - 1 → s.ξ r = 1
  retained_pos : 0 < s.retained
  discarded_pos : 0 < 1 - s.retained
  nonneg : ∀ t, 0 ≤ t → ∀ᵐ V ∂volume, 0 ≤ s.F t V
  energy_law : ∀ t, 0 ≤ t → PreservesEnergyLaw (s.reference 0) (s.F t)
  full_int : ∀ t, 0 ≤ t → Integrable (entropyDensity (s.F t) (s.reference t))
  low_int : ∀ t, 0 ≤ t → Integrable (entropyDensity (s.low t) (s.reference t))
  high_int : ∀ t, 0 ≤ t → Integrable (entropyDensity (s.high t) (s.reference t))
  high_bound : ∀ t, 0 ≤ t →
    (1 - s.retained) * normalizedEntropy (s.high t) (s.reference t) ≤ A * exp (-a * N)
  time_int : ∀ t, 0 ≤ t → IntervalIntegrable (fun r => -s.loss r + s.defect r) volume 0 t
  evolution : ∀ t, 0 ≤ t →
    s.lowEntropy t ≤ s.lowEntropy 0 + ∫ r in (0 : ℝ)..t, -s.loss r + s.defect r
  defect_bound : ∀ R, 0 < R → ∀ t, 0 ≤ t →
    s.defect t ≤ s.loss t + C * R * (s.lowEntropy t + 1 / N) + C * exp (-c * R ^ 2)

variable {L A a C c : ℝ}

theorem finiteTime (hN : 2 ≤ N) (hL : 0 < L) (hA : 2 ≤ A) (ha : a ∈ Ioc (0 : ℝ) 2)
    (hC : 0 ≤ C) (hc : 0 < c) (h : s.Estimates L A a C c) (T : ℝ) (hT : 0 ≤ T) :
    s.fullEntropy T ≤ finiteTimeConstant A a C c / N *
      exp (finiteTimeConstant A a C c * T * √(log N)) := by
  have hm (t : ℝ) (ht : 0 ≤ t) : (∫ V, s.reference t V) = 1 :=
    tensorDensity_mass_one (h.mass t ht)
  have href (t : ℝ) (ht : 0 ≤ t) : ∀ᵐ V ∂volume, 0 < s.reference t V :=
    ae_of_all _ (tensorDensity_pos (h.positive t ht))
  have hmass (t : ℝ) (ht : 0 ≤ t) :
      (∫ V, energyCutoff s.ξ V * s.F t V) = s.retained :=
    (h.energy_law t ht).cutoffMass_eq
      (Integrable.of_integral_ne_zero ((hm 0 le_rfl).trans_ne one_ne_zero))
      h.cutoff_measurable h.cutoff_range
  have hχ : ∀ᵐ V : Configuration N ∂volume, energyCutoff s.ξ V ∈ Icc (0 : ℝ) 1 :=
    ae_of_all _ fun V => h.cutoff_range _
      (div_nonneg ((Nat.cast_nonneg _).trans (energy_ge_count V)) (Nat.cast_nonneg _))
  apply finite_time_entropy_bound (H := s.fullEntropy) (L := s.lowEntropy)
    (D := s.loss) (V := s.defect) hN hT (by linarith : 0 ≤ A) ha.1 hC hc
  · intro t ht
    have m : (∫ V, s.low t V) = 1 := integral_localizedDensity h.retained_pos (hmass t ht.1)
    refine normalizedEntropy_nonneg ?_ (href t ht.1)
      (Integrable.of_integral_ne_zero (m.trans_ne one_ne_zero))
      (Integrable.of_integral_ne_zero ((hm t ht.1).trans_ne one_ne_zero))
      (h.low_int t ht.1) m (hm t ht.1)
    filter_upwards [hχ, h.nonneg t ht.1] with V hv hf
    exact div_nonneg (mul_nonneg hv.1 hf) h.retained_pos.le
  · unfold lowEntropy low
    rw [h.product_initial]
    apply (normalizedEntropy_localized_of_gaussian (N := N) (by omega) hL
      (h.positive 0 le_rfl) (h.mass 0 le_rfl) h.gaussian
      h.cutoff_measurable h.cutoff_range h.cutoff_one).trans
    exact mul_le_mul (div_le_div_of_nonneg_right hA (by positivity))
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ha.2) (by positivity)))
      (exp_pos _).le (div_nonneg (by linarith) (by positivity))
  · exact normalizedEntropy_branch_transfer h.retained_pos h.discarded_pos (by ring)
      hχ (h.nonneg T hT) (href T hT) (hmass T hT) (hm T hT)
      (h.full_int T hT) (h.low_int T hT) (h.high_int T hT) (h.high_bound T hT)
  · exact h.time_int T hT
  · exact fun t ht => h.evolution t ht.1
  · exact fun R hR t ht => h.defect_bound R hR t ht.1

/-- Constants for the uniform bound are chosen before the particle count,
the density curves and the observation time. Comparison is Lemma 6.2. -/
theorem uniformTime {B b : ℝ} (hL : 0 < L) (hA : 2 ≤ A) (ha : a ∈ Ioc (0 : ℝ) 2)
    (hC : 0 ≤ C) (hc : 0 < c) (hB : 0 < B) (hb : 0 < b) :
    ∃ K > (0 : ℝ), ∃ d > (0 : ℝ), ∀ {n : ℕ}, 2 ≤ n → ∀ u : LocalizedFlow n,
      u.Estimates L A a C c →
      (∀ r t, 0 ≤ r → r ≤ t → u.fullEntropy t ≤
        B * u.fullEntropy r + B * exp (-b * r ^ (2 / 5 : ℝ))) →
      sSup (u.fullEntropy '' Ici 0) ≤ K * exp (-d * (log n) ^ (1 / 5 : ℝ)) := by
  have hK := finiteTimeConstant_pos (by linarith : 0 ≤ A) ha.1 C c
  obtain ⟨K, hK', d, hd, h⟩ := uniformTimeEntropySup hK hB hb
  refine ⟨K, hK', d, hd, ?_⟩
  intro n hn u hu hcomp
  exact (h (N := n) (by omega) u.fullEntropy
    (u.finiteTime hn hL hA ha hC hc hu) hcomp).1

end LocalizedFlow
end FengWangKac
