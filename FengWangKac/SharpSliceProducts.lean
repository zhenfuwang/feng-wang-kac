import FengWangKac.SharpControlFlow

/-! # Convergence in L¹ for tensor products of early time slices -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology
namespace FengWangKac.Sharp

variable {n k : ℕ} {t T K B : ℝ} {F G X Y : Configuration n → ℝ}

theorem l1_of_common_mass {U : ℕ → Configuration n → ℝ}
    (h₀ : ∀ V, 0 ≤ F V) (hm : (∫ V, F V) = 1)
    (hU : ∀ i V, 0 ≤ U i V) (hm' : ∀ i, (∫ V, U i V) = 1)
    (h : ∀ V, Tendsto (fun i => U i V) atTop (𝓝 (F V))) :
    Tendsto (fun i => ∫ V, |U i V - F V|) atTop (𝓝 0) := by
  have hf := Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
  have hu (i) := Integrable.of_integral_ne_zero ((hm' i).trans_ne one_ne_zero)
  let A := fun i V => min (U i V) (F V)
  have ha (i) : Integrable (A i) := (hu i).inf hf
  have ht : Tendsto (fun i => ∫ V, A i V) atTop (𝓝 (∫ V, F V)) := by
    refine tendsto_integral_of_dominated_convergence F
      (fun i => (ha i).aestronglyMeasurable) hf ?_ ?_
    · intro i
      filter_upwards with V
      rw [Real.norm_of_nonneg (show 0 ≤ A i V from le_min (hU i V) (h₀ V))]
      exact min_le_right _ _
    filter_upwards with V
    simpa only [min_self] using (h V).min (tendsto_const_nhds (x := F V))
  have he (i) : (∫ V, |U i V - F V|) = 2 - 2 * (∫ V, A i V) := by
    have he' (V) : |U i V - F V| = U i V + F V - 2*A i V := by
      unfold A
      rcases le_total (U i V) (F V) with hv|hv
      · rw [min_eq_left hv,abs_of_nonpos (sub_nonpos.mpr hv)]
        ring
      rw [min_eq_right hv,abs_of_nonneg (sub_nonneg.mpr hv)]
      ring
    simp_rw [he']
    rw [integral_sub ((hu i).add'' hf) ((ha i).const_mul _),integral_add (hu i) hf,
      integral_const_mul,hm' i,hm]
    ring
  simp_rw [he]
  rw [hm] at ht
  simpa using (tendsto_const_nhds (x := (2:ℝ))).sub (ht.const_mul 2)

variable {a : InitialBounds} {u : ℝ → Velocity → ℝ} {δ : ℕ → ℝ}

theorem tensor_slice_tendsto {D : Prop} (h : LocalLandauInputs a u D)
    (ht : 0 ≤ t) (hd : ∀ i, 0 ≤ δ i) (ht' : Tendsto δ atTop (𝓝 0))
    (V : Configuration n) :
    Tendsto (fun i => tensorDensity (u (t + δ i)) V) atTop (𝓝 (tensorDensity (u t) V)) := by
  have hs : Tendsto (fun i => t + δ i) atTop (𝓝[Ici 0] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun i => add_nonneg ht (hd i)⟩
    simpa using ht'.const_add t
  exact tendsto_finset_prod _ fun i _ => ((h.time_continuous (V i)) t ht).tendsto.comp hs

theorem tensor_slice_l1 {D : Prop} (h : LocalLandauInputs a u D)
    (hd : ∀ i, 0 ≤ δ i) (ht' : Tendsto δ atTop (𝓝 0)) (n : ℕ) :
    Tendsto (fun i => ∫ V : Configuration n,
      |tensorDensity (u (δ i)) V - tensorDensity (u 0) V|) atTop (𝓝 0) := by
  refine l1_of_common_mass (fun V => (tensorDensity_pos (h.pos 0 le_rfl) V).le)
    (tensorDensity_mass_one (h.mass 0 le_rfl))
    (fun i V => (tensorDensity_pos (h.pos _ (hd i)) V).le)
    (fun i => tensorDensity_mass_one (h.mass _ (hd i))) ?_
  intro V
  simpa only [zero_add] using tensor_slice_tendsto h le_rfl hd ht' V

end FengWangKac.Sharp
