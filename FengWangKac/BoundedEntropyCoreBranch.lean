import FengWangKac.BoundedEntropyCoreBasic
import FengWangKac.KacProductComparison
import FengWangKac.KacBoundedUniqueness

/-!
# Entropy monotonicity on the full and localized particle laws

The correction from normalizing an energy multiplier is a function of
energy. Conservation of the energy law cancels it between the endpoints.
This proves entropy contraction for both branches with no score field.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac

variable {N : ℕ} {F : ℝ → Configuration N → ℝ} {ψ : ℝ → ℝ} {q : ℝ}

/-- An energy localization changes the normalized absolute entropy by an
affine transformation of the weighted entropy. Its constant term is
independent of time, even when the weight vanishes. -/
theorem IsWeakKacSolution.absoluteEntropy_localized (hF : IsWeakKacSolution F)
    (hi : ∀ t, 0 ≤ t → Integrable (fun V => F t V * log (F t V)))
    (hc : ContDiff ℝ ∞ ψ) (hb : ∀ x, 0 ≤ x → ψ x ∈ Icc 0 1) (hq : 0 < q) :
    ∃ k : ℝ, ∀ t, 0 ≤ t → absoluteEntropy (localizedDensity (ψ ∘ energy) (F t) q) =
      weightedEntropy ψ (F t) / q + k := by
  let b := fun e => ψ e / q * log (ψ e / q)
  have hm : Measurable b :=
    ((hc.continuous.measurable.div_const q).mul (hc.continuous.measurable.div_const q).log)
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1 / q)).exists_bound_of_continuousOn
    continuous_mul_log.continuousOn
  have hj : Integrable (fun V => b (energy V) * F 0 V) := by
    refine (hF.integrable le_rfl).bdd_mul'
      (hm.comp contDiff_energy.continuous.measurable).aestronglyMeasurable (c := M) ?_
    filter_upwards with V
    have h := hb _ (ParticleEntropyLimit.energy_nonneg V)
    exact hM _ ⟨div_nonneg h.1 hq.le, div_le_div_of_nonneg_right h.2 hq.le⟩
  refine ⟨(∫ V, b (energy V) * F 0 V) / N, ?_⟩
  intro t ht
  obtain ⟨hjt,he⟩ := hF.preservesEnergyLaw ht _ hm hj
  have hw := ParticleEntropyLimit.weighted_integrable hc hb (hi t ht)
  have hv (V : Configuration N) :
      localizedDensity (ψ ∘ energy) (F t) q V * log (localizedDensity (ψ ∘ energy) (F t) q V) =
      ψ (energy V) * (F t V * log (F t V)) / q + b (energy V) * F t V := by
    have hm' := entropyDensity_mul (fun W => ψ (energy W) / q) (F t) (fun _ => 1)
      (V := V) zero_lt_one
    simp only [entropyDensity, div_one] at hm'
    rw [localizedDensity, Function.comp_apply, show ψ (energy V) * F t V / q =
      ψ (energy V) / q * F t V by ring, hm']
    unfold b
    ring
  simp only [absoluteEntropy, hv, weightedEntropy]
  rw [integral_add (hw.div_const _) hjt, integral_div, he]
  ring

theorem CompactEntropyContraction.localized (h : CompactEntropyContraction F)
    (hF : IsWeakKacSolution F)
    (hi : ∀ t, 0 ≤ t → Integrable (fun V => F t V * log (F t V)))
    (hc : ContDiff ℝ ∞ ψ) (hb : ∀ x, 0 ≤ x → ψ x ∈ Icc 0 1) (hq : 0 < q) :
    KacEntropyDecay (fun t => localizedDensity (ψ ∘ energy) (F t) q) := by
  obtain ⟨k,hk⟩ := hF.absoluteEntropy_localized hi hc hb hq
  refine ⟨(h.decay hi).integrable_localized hF hq
    (hc.continuous.measurable.comp continuous_energy.measurable)
    (ae_of_all _ fun V => hb _ (ParticleEntropyLimit.energy_nonneg V)), ?_⟩
  intro r hr t ht hrt
  dsimp only
  rw [hk t ht, hk r hr]
  exact add_le_add (div_le_div_of_nonneg_right (h.weighted hi hc hb hr ht hrt) hq.le) le_rfl

variable {a : InitialBounds} {b : LandauBounds} {g : Velocity → ℝ}

theorem UniqueWeakKacFrom.integrable_mul_log (hw : UniqueWeakKacFrom F)
    (hf : InitialDensity a g) (hi : F 0 = tensorDensity g) (hF : IsWeakKacSolution F)
    (t : ℝ) (ht : 0 ≤ t) : Integrable (fun V => F t V * log (F t V)) := by
  obtain ⟨C,hC,c,hc,D,hD,d,hd,he⟩ := hw.gaussian hf hi
  have hm := hF.integrable_energy_of_gaussian hi hf.pos hf.mass (ae_of_all _ hf.gaussian) ht
  exact integrable_mul_log_of_energy_envelope hC hc hD hd (hF.integrable ht) hm (he t ht)

namespace LocalizedFlow

variable {s : LocalizedFlow N} {L l U : ℝ}

theorem Core.retained_pos (h : s.Core L l U) (hN : 0 < N) (hL : 0 < L) :
    0 < s.retained L :=
  cutoffMass_pos_of_gaussian hN hL (fun v => ((h.profile 0 le_rfl).pos v).le)
    (h.profile 0 le_rfl).mass h.gaussian

/-- The high branch is controlled by the complementary multiplier, obtained
as a limit of compactly supported weights. -/
theorem core_of_compact (hN : 0 < N) (hu : ClassicalInputs a b s.f)
    (hi : s.F 0 = s.reference 0) (hF : IsWeakKacSolution s.F)
    (hw : KacEnvelope s.F) (hc : CompactEntropyContraction s.F)
    (hp : ∀ t, 0 ≤ t → GaussianProfile l U (s.f t)) : s.Core a.L₀ l U := by
  have hf := hu.initial
  have hfinit := hw.integrable_entropy hF (hF.integrable_energy_of_gaussian hi hf.pos
    hf.mass (ae_of_all _ hf.gaussian) le_rfl)
  have hq : 0 < 1 - s.retained a.L₀ := discardedMass_pos hN (tensorDensity_pos hf.pos)
    (tensorDensity_mass_one hf.mass) a.L₀
  refine ⟨hi,hp,ae_of_all _ hf.gaussian,hF,Or.inr ⟨hw.exchangeable hN hF hi,hc.decay hfinit,?_⟩⟩
  let ψ := fun x : ℝ => smoothCutoff a.L₀ (x / N)
  have hψ : ContDiff ℝ ∞ ψ := (smoothCutoff_smooth a.L₀).comp (contDiff_id.div_const _)
  refine hc.localized hF hfinit (ψ := fun e => 1 - ψ e) (contDiff_const.sub hψ) ?_ hq
  intro e he
  have h := smoothCutoff_range a.L₀ _ (div_nonneg he (Nat.cast_nonneg N))
  exact ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩

/-- Multiplying by the compact extension leaves the physical branch unchanged. -/
theorem low_eq_smoothLowWeight (s : LocalizedFlow N) (L : ℝ) :
    s.low L = fun t => localizedDensity (smoothLowWeight L N ∘ energy) (s.F t) (s.retained L) := by
  have he : smoothLowWeight L N ∘ energy (N := N) = energyCutoff (smoothCutoff L) :=
    funext (smoothLowWeight_energy L)
  rw [he]
  rfl

end LocalizedFlow
end FengWangKac
