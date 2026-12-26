import FengWangKac.SharpPowerPoint
import FengWangKac.SharpTailIntegrability

/-!
# Integrable spatial majorants uniform in time

The compact lower density bound permits replacing the unweighted
collision integral by the global entropy dissipation. No estimate
uniform in the radius or particle count is needed in this step.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology

namespace FengWangKac.Sharp.PowerLocal

variable {N : ℕ} {F G w : ℝ → Configuration N → ℝ}
  {A U : ℝ → Configuration N → Configuration N}
  {l L T a M B D : ℝ} {K : Set (Configuration N)}

def ReferenceCost (U : ℝ → Configuration N → Configuration N) (T : ℝ) : Prop :=
  ∀ K : Set (Configuration N), IsCompact K → ∃ J : ℝ, ∀ s ∈ Ioc 0 T, ∀ V ∈ K,
    collisionForm V (U s V) ≤ J

structure Area (F G : ℝ → Configuration N → ℝ) (U : ℝ → Configuration N → Configuration N)
    (w : ℝ → Configuration N → ℝ) (T : ℝ) (K : Set (Configuration N)) (D a M : ℝ) : Prop where
  lower : 0 < a
  pos : 0 < M
  density : ∀ s ∈ Icc 0 T, ∀ᵐ V ∂volume.restrict K, a ≤ F s V
  moment : ∀ s ∈ Icc 0 T, ∀ p ∈ Icc (1:ℝ) 2, IntegrableOn (powerDensity (F s) (G s) p) K
  bound : ∀ s ∈ Ioc 0 T, ∀ p ∈ Icc (1:ℝ) 2, ∀ v : ℝ, ‖v‖ ≤ D →
    ∀ᵐ V ∂volume.restrict K, Point (F s) (G s) (U s) (w s) p v M V

theorem area (hF : Input F A l L T) (hG : PowerReference G U w T)
    (hc : ReferenceCost U T) (hK : IsCompact K) (hD : 0 ≤ D) :
    ∃ a M, Area F G U w T K D a M := by
  obtain ⟨J,hJ⟩ := hc K hK
  obtain ⟨b,hb,C,hC,hg,hw⟩ := hG.local_bounds K hK
  obtain ⟨E,hE⟩ := hK.exists_bound_of_continuousOn continuous_energy.continuousOn
  let a := exp (-L * E)
  let x := exp (L * N)
  have ha : 0 < a := exp_pos _
  obtain ⟨R,hR,hr⟩ := compact_bounds ha hb x C 1 D C
  have hf (s) (hs : s ∈ Icc 0 T) : ∀ᵐ V ∂volume.restrict K, F s V ∈ Icc a x := by
    filter_upwards [ae_restrict_mem hK.measurableSet,
      ae_restrict_of_ae (hF.envelope _ hs).bounds] with V hv h
    have he := (le_abs_self _).trans (hE V hv)
    have he' := (Nat.cast_nonneg N).trans (energy_ge_count V)
    exact ⟨(exp_le_exp.mpr (mul_le_mul_of_nonpos_left he (neg_nonpos.mpr hF.upper.le))).trans h.1,
      h.2.trans (exp_le_exp.mpr (sub_le_self _ (mul_nonneg hF.lower.le he')))⟩
  let M := max R (max C J)
  have hr' : R ≤ M := le_max_left _ _
  have hc' : C ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hj' : J ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨a,M,ha,hR.trans_le hr',fun s h => (hf _ h).mono fun _ hV => hV.1,?_,?_⟩
  · intro s hs p hp
    have hi : AEStronglyMeasurable (powerDensity (F s) (G s) p) volume :=
      ((hG.space s hs).measurable.aemeasurable.mul
        (((hF.envelope _ hs).integrable.aemeasurable.div
          (hG.space s hs).aemeasurable).pow_const p)).aestronglyMeasurable
    refine (integrableOn_const (C := R) hK.measure_ne_top).mono' hi.restrict ?_
    filter_upwards [ae_restrict_mem hK.measurableSet,hf s hs] with V hv h
    simpa only [moment,one_mul,powerDensity] using (hr 1 _ _ _ 0 0 (by simp) h
      (hg s hs V hv) hp (by simpa using hD) (by simpa using hC.le)).1
  · intro s hs p hp v hv
    have hs' := Ioc_subset_Icc_self hs
    filter_upwards [ae_restrict_mem hK.measurableSet,hf s hs'] with V hV h
    have hx := hr 1 _ _ _ v (w s V) (by simp) h (hg s hs' V hV) hp hv (hw s hs V hV).1
    refine ⟨hR.trans_le hr',hp,?_,hx.2.2.trans hr',?_,(hw s hs V hV).1.trans hc',
      (hJ s hs V hV).trans hj'⟩
    · simpa only [moment,one_mul,powerDensity,Real.norm_eq_abs] using hx.1.trans hr'
    · have hz := (hr 1 _ _ _ v 0 (by simp) h (hg s hs' V hV) hp hv
        (by simpa using hC.le)).2.2.trans hr'
      simp only [source,moment,mul_zero,sub_zero,one_mul,Real.norm_eq_abs] at hz
      rw [mul_comm]
      exact hz

def budget (K : Set (Configuration N)) (a M : ℝ) (F : Configuration N → ℝ)
    (A : Configuration N → Configuration N) :=
  constant M * (volume.real K + ((N:ℝ) / a) * dissipation F A)

private theorem scalar_le {x y a n : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (hy : a ≤ y) (hn : 0 < n) :
    x ≤ n / a * (x * y / n) := by
  calc
    x = n / a * (x * a / n) := by field_simp
    _ ≤ _ := by gcongr

private theorem cost_integral {K : Set (Configuration N)} (hK : IsCompact K)
    {u z : Configuration N → ℝ} {c C : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hi : Integrable z) (hd : ∀ᵐ V ∂volume, 0 ≤ z V)
    (hm : AEMeasurable u volume) (hu : ∀ V, 0 ≤ u V)
    (he : ∀ᵐ V ∂volume.restrict K, u V ≤ c * z V) :
    IntegrableOn (fun V => C * (1 + u V)) K ∧
      (∫ V in K, C * (1 + u V)) ≤ C * (volume.real K + c * ∫ V, z V) := by
  have hz : IntegrableOn (fun V => c * z V) K := (hi.const_mul c).integrableOn
  have hE : IntegrableOn u K := hz.mono' hm.aestronglyMeasurable.restrict
    (he.mono fun V hv => (Real.norm_of_nonneg (hu V)).trans_le hv)
  have h₁ : IntegrableOn (fun _ => (1:ℝ)) K := integrableOn_const hK.measure_ne_top
  refine ⟨(h₁.add hE).const_mul C,?_⟩
  rw [integral_const_mul,integral_add h₁ hE,setIntegral_const,smul_eq_mul,mul_one]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hC
  have hb := integral_mono_ae hE hz he
  rw [integral_const_mul] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (setIntegral_le_integral hi hd) hc)

private theorem score_form_measurable {N : ℕ} {P : Configuration N → ℝ}
    {S : Configuration N → Configuration N} (hf : PowerEnvelope l L P)
    (hw : HasWeakScore P S) : AEMeasurable (fun V => collisionForm V (S V)) volume := by
  have hm := hf.score_measurable hw
  refine (mixed_measurable hm hm).congr ?_
  filter_upwards with V
  simp only [KacEntropyYoung.mixed,collisionForm,pairCost,Finset.filter_lt_eq_Ioi]

private theorem dissipation_pos {N : ℕ} {P : Configuration N → ℝ}
    (S : Configuration N → Configuration N) (hf : PowerEnvelope l L P) :
    ∀ᵐ V ∂volume, 0 ≤ dissipationDensity P S V := by
  filter_upwards [hf.nonneg] with V hv
  exact div_nonneg (mul_nonneg (collisionForm_nonneg V (S V)) hv) (Nat.cast_nonneg _)

private theorem local_control {P : Configuration N → ℝ} (S : Configuration N → Configuration N)
    (hn : 0 < N) (ha : 0 < a) (hf : ∀ᵐ V ∂volume.restrict K, a ≤ P V) :
    ∀ᵐ V ∂volume.restrict K, collisionForm V (S V) ≤ (N:ℝ) / a * dissipationDensity P S V := by
  filter_upwards [hf] with V hv
  exact scalar_le (collisionForm_nonneg V (S V)) ha hv (Nat.cast_pos.mpr hn)

theorem area_major (ha : Area F G U w T K D a M) (hn : 0 < N) (hK : IsCompact K)
    {s : ℝ} (hs : s ∈ Icc 0 T) (hf : PowerEnvelope l L (F s))
    (hw : HasWeakScore (F s) (A s)) (hi : Integrable (dissipationDensity (F s) (A s))) :
    IntegrableOn (major M (A s)) K ∧
      (∫ V in K, major M (A s) V) ≤ budget K a M (F s) (A s) := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast hn
  have h₁ := dissipation_pos (A s) hf
  have h₂ := score_form_measurable hf hw
  have h₃ := local_control (A s) hn ha.lower (ha.density s hs)
  have hx := cost_integral hK (div_nonneg hN.le ha.lower.le) (constant_pos ha.pos).le hi
    h₁ h₂ (fun V => collisionForm_nonneg V (A s V)) h₃
  exact hx

end FengWangKac.Sharp.PowerLocal
