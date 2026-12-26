import FengWangKac.ParticleMollifierBound

/-!
# Products of mollified L² fields

Either or both fields may be mollified. A varying scalar multiplier
may be merely measurable, provided it is uniformly bounded and
converges almost everywhere. The same estimate holds for the integral
of the absolute value, and the convergence is strong in L¹.
-/

noncomputable section
open MeasureTheory Filter Real
open scoped InnerProductSpace Topology

namespace FengWangKac

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {g h : Configuration N → E} {c : ℕ → Configuration N → ℝ}
  {d : Configuration N → ℝ} {C : ℝ}

namespace ParticleIntegralLimit

private structure Approximation (G : ℕ → Configuration N → E)
    (g : Configuration N → E) (q : ℕ → Configuration N → ℝ) : Prop where
  measurable : ∀ n, AEStronglyMeasurable (G n) volume
  converges : ∀ᵐ V ∂volume, Tendsto (fun n => G n V) atTop (𝓝 (g V))
  bound : ∀ n V, ‖G n V‖ ^ 2 ≤ q n V
  integrable : ∀ n, Integrable (q n)
  limit : Integrable (fun V => ‖g V‖ ^ 2)
  mass : ∀ n, (∫ V, q n V) = ∫ V, ‖g V‖ ^ 2
  converges_sq : ∀ᵐ V ∂volume, Tendsto (fun n => q n V) atTop (𝓝 (‖g V‖ ^ 2))

omit [InnerProductSpace ℝ E] in
private theorem fixed (hg : MemLp g 2 volume) :
    Approximation (fun _ => g) g (fun _ V => ‖g V‖ ^ 2) := by
  have hi := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  exact ⟨fun _ => hg.aestronglyMeasurable,ae_of_all _ fun _ => tendsto_const_nhds,
    fun _ _ => le_rfl,fun _ => hi,hi,fun _ => rfl,ae_of_all _ fun _ => tendsto_const_nhds⟩

private theorem mollified [CompleteSpace E] (hg : MemLp g 2 volume) :
    Approximation (fun n => particleMollify n g) g
      (fun n => particleMollify n (fun V => ‖g V‖ ^ 2)) := by
  have hi := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  exact ⟨fun n => (particleMollify_memLp hg n).aestronglyMeasurable,
    particleMollify_ae_tendsto (hg.locallyIntegrable (by norm_num)),
    particleMollify_sq_pointwise hg,particleMollify_integrable hi,hi,particleMollify_integral hi,
    particleMollify_ae_tendsto hi.locallyIntegrable⟩

private theorem product {G H : ℕ → Configuration N → E} {q r : ℕ → Configuration N → ℝ}
    (hg : Approximation G g q) (hh : Approximation H h r)
    (hC : 0 ≤ C) (hc : ∀ n, AEMeasurable (c n) volume)
    (hb : ∀ n, ∀ᵐ V ∂volume, |c n V| ≤ C)
    (hl : ∀ᵐ V ∂volume, Tendsto (fun n => c n V) atTop (𝓝 (d V))) :
    ParticleIntegralLimit (fun n V => c n V * ⟪G n V,H n V⟫_ℝ)
      (fun V => d V * ⟪g V,h V⟫_ℝ) (C * ((∫ V, ‖g V‖ ^ 2) + ∫ V, ‖h V‖ ^ 2)) := by
  let Z := fun n V => C * (q n V + r n V)
  let z := fun V => C * (‖g V‖ ^ 2 + ‖h V‖ ^ 2)
  refine of_majorant (Z := Z) (z := z) ?_ ?_
    (fun n => ((hg.integrable n).add (hh.integrable n)).const_mul C)
    ((hg.limit.add hh.limit).const_mul C) ?_ ?_ ?_ ?_
  · intro n
    exact (hc n).aestronglyMeasurable.mul ((hg.measurable n).inner (hh.measurable n))
  · filter_upwards [hl,hg.converges,hh.converges] with V hv h₁ h₂
    exact hv.mul (h₁.inner h₂)
  · filter_upwards [hg.converges_sq,hh.converges_sq] with V h₁ h₂
    exact tendsto_const_nhds.mul (h₁.add h₂)
  · intro n
    filter_upwards [hb n] with V hv
    rw [abs_mul]
    apply mul_le_mul hv _ (abs_nonneg _) hC
    refine (abs_real_inner_le_norm _ _).trans ?_
    linarith only [hg.bound n V,hh.bound n V,sq_nonneg (‖G n V‖ - ‖H n V‖),
      sq_nonneg ‖G n V‖,sq_nonneg ‖H n V‖]
  · intro n
    unfold Z
    rw [integral_const_mul,integral_add (hg.integrable n) (hh.integrable n),hg.mass n,hh.mass n]
  · unfold z
    rw [integral_const_mul,integral_add hg.limit hh.limit]

end ParticleIntegralLimit

open ParticleIntegralLimit

variable [CompleteSpace E]

/-- Both fields are mollified at the same scale. -/
theorem particleMollify_inner_mul (hg : MemLp g 2 volume) (hh : MemLp h 2 volume)
    (hC : 0 ≤ C) (hc : ∀ n, AEMeasurable (c n) volume)
    (hb : ∀ n, ∀ᵐ V ∂volume, |c n V| ≤ C)
    (hl : ∀ᵐ V ∂volume, Tendsto (fun n => c n V) atTop (𝓝 (d V))) :
    ParticleIntegralLimit (fun n V => c n V * ⟪particleMollify n g V,particleMollify n h V⟫_ℝ)
      (fun V => d V * ⟪g V,h V⟫_ℝ) (C * ((∫ V, ‖g V‖ ^ 2) + ∫ V, ‖h V‖ ^ 2)) :=
  product (mollified hg) (mollified hh) hC hc hb hl

/-- Only the first field is mollified. -/
theorem particleMollify_inner_mul_left (hg : MemLp g 2 volume) (hh : MemLp h 2 volume)
    (hC : 0 ≤ C) (hc : ∀ n, AEMeasurable (c n) volume)
    (hb : ∀ n, ∀ᵐ V ∂volume, |c n V| ≤ C)
    (hl : ∀ᵐ V ∂volume, Tendsto (fun n => c n V) atTop (𝓝 (d V))) :
    ParticleIntegralLimit (fun n V => c n V * ⟪particleMollify n g V,h V⟫_ℝ)
      (fun V => d V * ⟪g V,h V⟫_ℝ) (C * ((∫ V, ‖g V‖ ^ 2) + ∫ V, ‖h V‖ ^ 2)) :=
  product (mollified hg) (fixed hh) hC hc hb hl

/-- Only the second field is mollified. -/
theorem particleMollify_inner_mul_right (hg : MemLp g 2 volume) (hh : MemLp h 2 volume)
    (hC : 0 ≤ C) (hc : ∀ n, AEMeasurable (c n) volume)
    (hb : ∀ n, ∀ᵐ V ∂volume, |c n V| ≤ C)
    (hl : ∀ᵐ V ∂volume, Tendsto (fun n => c n V) atTop (𝓝 (d V))) :
    ParticleIntegralLimit (fun n V => c n V * ⟪g V,particleMollify n h V⟫_ℝ)
      (fun V => d V * ⟪g V,h V⟫_ℝ) (C * ((∫ V, ‖g V‖ ^ 2) + ∫ V, ‖h V‖ ^ 2)) :=
  product (fixed hg) (mollified hh) hC hc hb hl

end FengWangKac
