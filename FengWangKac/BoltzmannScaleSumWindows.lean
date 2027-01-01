import FengWangKac.BoltzmannScaleSumTime

/-! # Averaging a moving terminal window against a finite measure -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace ScaleSum
open Appendix.Regularized Fisher Fisher.LocalCap Fisher.Clipped
open Higher (basis norm_basis)
open Fisher.LocalCap.Nested.Endpoint.Polynomial
open LocalMass LocalMass.Interior
open LogPeak
open MassTime (radius_pos radius_one)
local notation "dy" => MassTime.radius

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i k j₀ : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y H N Z G E Q p q θ c₀ A₀ R₀ L₀ j σ : ℝ}
variable {W : ℕ → ℝ} {X₀ : ℕ → Velocity} {Z₀ : ℝ → ℝ}
variable {μ : Measure ℝ} {a₀ a₁ a₂ a₃ a₄ : ℝ}

def region (d : ℝ) := {z : ℝ × ℝ | z.2 ∈ Ico z.1 (z.1+d)}

def kernel (Z₀ : ℝ → ℝ) (d : ℝ) :=
  (region d).indicator (fun z : ℝ × ℝ => Z₀ z.1)

def window (Z₀ : ℝ → ℝ) (U d T : ℝ) :=
  ∫ s in Ioc 0 U, kernel Z₀ d (s,T)

theorem kernel_int [IsFiniteMeasure μ] (hc : Continuous Z₀) (U d : ℝ) :
    Integrable (kernel Z₀ d) ((volume.restrict (Ioc 0 U)).prod μ) := by
  have hi : Integrable Z₀ (volume.restrict (Ioc 0 U)) :=
    hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  exact (hi.comp_fst μ).indicator
    ((measurableSet_le measurable_fst measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_fst.add_const d)))

theorem window_nn (hz : ∀ s, 0 ≤ Z₀ s) (U d T : ℝ) : 0 ≤ window Z₀ U d T :=
  integral_nonneg fun _ => indicator_nonneg (fun _ _ => hz _) _

theorem window_eq (ht : T ∈ Ioc (0:ℝ) U) (hd : 0 < d) :
    window Z₀ U d T = ∫ s in max 0 (T-d)..T, Z₀ s := by
  have hi : max 0 (T-d) ≤ T := max_le ht.1.le (sub_le_self _ hd.le)
  rw [window,intervalIntegral.integral_of_le hi,← integral_indicator measurableSet_Ioc,
    ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  refine ae_of_all _ fun s => ?_
  have he : (s ∈ Ioc (0:ℝ) U ∧ (s,T) ∈ region d) ↔ s ∈ Ioc (max 0 (T-d)) T := by
    simp only [region,mem_setOf_eq,mem_Ico,mem_Ioc,max_lt_iff]
    have hx := ht.2
    constructor <;> grind
  by_cases hs : s ∈ Ioc (max 0 (T-d)) T
  · rw [indicator_of_mem hs,indicator_of_mem (he.mpr hs).1,kernel,indicator_of_mem (he.mpr hs).2]
  rw [indicator_of_notMem hs]
  by_cases h : s ∈ Ioc (0:ℝ) U
  · rw [indicator_of_mem h,kernel,indicator_of_notMem (show (s,T) ∉ region d from
      fun hh => hs (he.mp ⟨h,hh⟩))]
  rw [indicator_of_notMem h]

theorem window_expected [IsFiniteMeasure μ] (hc : Continuous Z₀) (hz : ∀ s, 0 ≤ Z₀ s)
    (hd : ∀ s, μ.real (Ico s (s+d)) ≤ K) (U : ℝ) :
    Expected μ (window Z₀ U d) (K * (∫ s in Ioc 0 U, Z₀ s)) := by
  have hi := kernel_int (μ := μ) hc U d
  refine ⟨hi.integral_prod_right,?_⟩
  unfold window
  rw [← integral_prod_symm _ hi,integral_prod _ hi,← integral_const_mul]
  refine integral_mono hi.integral_prod_left
    ((hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul _) (fun s => ?_)
  have he : (fun T => kernel Z₀ d (s,T)) = (Ico s (s+d)).indicator (fun _ => Z₀ s) := by
    funext T
    simp only [kernel,indicator,region,mem_setOf_eq]
  rw [he,integral_indicator measurableSet_Ico,setIntegral_const,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hd s) (hz s)

end ScaleSum
end FengWangKac.Boltzmann.Continuation.Viscosity
