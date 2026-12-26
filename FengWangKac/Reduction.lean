import FengWangKac.Conservation
import FengWangKac.BranchEntropy
import FengWangKac.Cutoff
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
  P : ℝ → Configuration N → Configuration N
  defect : ℝ → ℝ

namespace LocalizedFlow

variable {N : ℕ} (s : LocalizedFlow N)

def reference (t : ℝ) : Configuration N → ℝ := tensorDensity (s.f t)
def retained (L : ℝ) : ℝ := cutoffMass (smoothCutoff L) (s.reference 0)
def low (L : ℝ) (t : ℝ) := localizedDensity (energyCutoff (smoothCutoff L)) (s.F t) (s.retained L)
def high (L : ℝ) (t : ℝ) := localizedDensity (1 - energyCutoff (smoothCutoff L)) (s.F t) (1 - s.retained L)
def fullEntropy (t : ℝ) := normalizedEntropy (s.F t) (s.reference t)
def lowEntropy (L : ℝ) (t : ℝ) := normalizedEntropy (s.low L t) (s.reference t)
def loss (L : ℝ) (t : ℝ) := dissipation (s.low L t) (s.P t)

/-- The hypotheses used by the reduction. The two exponential constants of
the high-energy bound can be weakened so that A ≥ 2 and a ≤ 2. -/
structure Estimates (L A a C c : ℝ) : Prop where
  product_initial : s.F 0 = s.reference 0
  positive : ∀ t, 0 ≤ t → ∀ v, 0 < s.f t v
  mass : ∀ t, 0 ≤ t → (∫ v, s.f t v) = 1
  gaussian : ∀ᵐ v ∂volume, s.f 0 v ≤ L * exp (-‖v‖ ^ 2 / L)
  kac : IsWeakKacSolution s.F
  full_int : ∀ t, 0 ≤ t → Integrable (entropyDensity (s.F t) (s.reference t))
  high_bound : ∀ t, 0 ≤ t →
    (1 - s.retained L) * normalizedEntropy (s.high L t) (s.reference t) ≤ A * exp (-a * N)
  time_int : ∀ t, 0 ≤ t → IntervalIntegrable (fun r => -s.loss L r + s.defect r) volume 0 t
  evolution : ∀ t, 0 ≤ t →
    s.lowEntropy L t ≤ s.lowEntropy L 0 + ∫ r in (0 : ℝ)..t, -s.loss L r + s.defect r
  defect_bound : ∀ R, 0 < R → ∀ t, 0 ≤ t →
    s.defect t ≤ s.loss L t + C * R * (s.lowEntropy L t + 1 / N) + C * exp (-c * R ^ 2)

variable {L A a C c : ℝ}

theorem Estimates.energy_law {s : LocalizedFlow N} (h : s.Estimates L A a C c)
    (t : ℝ) (ht : 0 ≤ t) : PreservesEnergyLaw (s.reference 0) (s.F t) := by
  rw [← h.product_initial]
  exact h.kac.preservesEnergyLaw ht

theorem finiteTime (hN : 2 ≤ N) (hL : 0 < L) (hA : 2 ≤ A) (ha : a ∈ Ioc (0 : ℝ) 2)
    (hC : 0 ≤ C) (hc : 0 < c) (h : s.Estimates L A a C c) (T : ℝ) (hT : 0 ≤ T) :
    s.fullEntropy T ≤ finiteTimeConstant A a C c / N *
      exp (finiteTimeConstant A a C c * T * √(log N)) := by
  have hm (t : ℝ) (ht : 0 ≤ t) : (∫ V, s.reference t V) = 1 :=
    tensorDensity_mass_one (h.mass t ht)
  have href (t : ℝ) (ht : 0 ≤ t) : ∀ᵐ V ∂volume, 0 < s.reference t V :=
    ae_of_all _ (tensorDensity_pos (h.positive t ht))
  have hp : 0 < s.retained L := cutoffMass_pos_of_gaussian (by omega : 0 < N) hL
    (fun v => (h.positive 0 le_rfl v).le) (h.mass 0 le_rfl) h.gaussian
  have hq : 0 < 1 - s.retained L :=
    discardedMass_pos (by omega : 0 < N) (tensorDensity_pos (h.positive 0 le_rfl))
      (hm 0 le_rfl) L
  have hmass (t : ℝ) (ht : 0 ≤ t) :
      (∫ V, energyCutoff (smoothCutoff L) V * s.F t V) = s.retained L :=
    (h.energy_law t ht).cutoffMass_eq
      (Integrable.of_integral_ne_zero ((hm 0 le_rfl).trans_ne one_ne_zero))
      (smoothCutoff_measurable L) (smoothCutoff_range L)
  have hχ : ∀ᵐ V : Configuration N ∂volume, energyCutoff (smoothCutoff L) V ∈ Icc (0 : ℝ) 1 :=
    ae_of_all _ fun V => (smoothCutoff_range L) _
      (div_nonneg ((Nat.cast_nonneg _).trans (energy_ge_count V)) (Nat.cast_nonneg _))
  have hχm := (energyCutoff_smooth (N := N) L).continuous.measurable
  have iF (t : ℝ) (ht : 0 ≤ t) : Integrable (s.F t) :=
    (h.energy_law t ht).integrable
      (Integrable.of_integral_ne_zero ((hm 0 le_rfl).trans_ne one_ne_zero))
  have ilo (t : ℝ) (ht : 0 ≤ t) : Integrable (entropyDensity (s.low L t) (s.reference t)) :=
    integrable_entropyDensity_localized hp hχm hχ (iF t ht) (href t ht) (h.full_int t ht)
  have ihi : Integrable (entropyDensity (s.high L T) (s.reference T)) := by
    refine integrable_entropyDensity_localized hq (measurable_const.sub hχm) ?_
      (iF T hT) (href T hT) (h.full_int T hT)
    filter_upwards [hχ] with V hV
    exact ⟨sub_nonneg.mpr hV.2, sub_le_self _ hV.1⟩
  apply finite_time_entropy_bound (H := s.fullEntropy) (L := s.lowEntropy L)
    (D := s.loss L) (V := s.defect) hN hT (by linarith : 0 ≤ A) ha.1 hC hc
  · intro t ht
    have m : (∫ V, s.low L t V) = 1 := integral_localizedDensity hp (hmass t ht.1)
    refine normalizedEntropy_nonneg ?_ (href t ht.1)
      (Integrable.of_integral_ne_zero (m.trans_ne one_ne_zero))
      (Integrable.of_integral_ne_zero ((hm t ht.1).trans_ne one_ne_zero))
      (ilo t ht.1) m (hm t ht.1)
    filter_upwards [hχ, h.kac.nonneg t ht.1] with V hv hf
    exact div_nonneg (mul_nonneg hv.1 hf) hp.le
  · unfold lowEntropy low
    rw [h.product_initial]
    apply (normalizedEntropy_localized_of_gaussian (N := N) (by omega) hL
      (h.positive 0 le_rfl) (h.mass 0 le_rfl) h.gaussian
      (smoothCutoff_measurable L) (smoothCutoff_range L) (smoothCutoff_one L)).trans
    exact mul_le_mul (div_le_div_of_nonneg_right hA (by positivity))
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ha.2) (by positivity)))
      (exp_pos _).le (div_nonneg (by linarith) (by positivity))
  · exact normalizedEntropy_branch_transfer hp hq (by ring)
      hχ (h.kac.nonneg T hT) (href T hT) (hmass T hT) (hm T hT)
      (h.full_int T hT) (ilo T hT) ihi (h.high_bound T hT)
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
