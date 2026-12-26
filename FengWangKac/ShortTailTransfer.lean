import FengWangKac.ShortTailInitial
import FengWangKac.LateEntropy
import FengWangKac.KacEnvelopeDrop
import FengWangKac.BoundedEntropyCoreBranch

/-!
# Transfer of the initial logarithmic pairing estimate to the high branch

The high branch has the same positive mass at both endpoints. Its normalized
absolute entropy is nonincreasing. The only remaining change of relative
entropy comes from the pairing with the time-dependent reference law.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac

variable {N : ℕ} {a : InitialBounds}
  {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
  {F : ℝ → Configuration N → ℝ} {B t : ℝ}

namespace ShortTail

/-- The complementary energy weight inherits the absolute entropy contraction. -/
theorem high_contraction (hn : 0 < N) {g : Velocity → ℝ} (hi : InitialDensity a g)
    (hF : IsWeakKacSolution F) (h₀ : F 0 = tensorDensity g) :
    KacEntropyDecay (fun t => localizedDensity (weight a.L₀) (F t) (discarded a.L₀ g N)) := by
  have he := hF.integrable_energy_of_gaussian h₀ hi.pos hi.mass (ae_of_all _ hi.gaussian) le_rfl
  have hw := hF.product_envelope hn hi (Filter.EventuallyEq.of_eq h₀)
  let ψ := fun x : ℝ => smoothCutoff a.L₀ (x / N)
  have hψ : ContDiff ℝ ∞ ψ := (smoothCutoff_smooth a.L₀).comp (contDiff_id.div_const _)
  refine (hw.entropy_contraction hn hF he).localized hF (hw.integrable_entropy hF he)
    (ψ := fun x => 1 - ψ x) (contDiff_const.sub hψ) ?_ (discarded_pos hn hi)
  intro x hx
  have h := smoothCutoff_range a.L₀ _ (div_nonneg hx (Nat.cast_nonneg N))
  exact ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩

/-- Identify the unnormalized logarithmic pairing without a lower bound on
the cutoff. Both entropy integrands vanish wherever the localized law does. -/
theorem entropy_split {g : Velocity → ℝ} {L q : ℝ} {D : Configuration N → ℝ}
    (hq : 0 < q) (hi : Integrable D) (hp : EntropyPair D (tensorDensity g))
    (ha : Integrable (fun V => localizedDensity (weight L) D q V *
      log (localizedDensity (weight L) D q V))) :
    Integrable (fun V => logTensor g V * branch L D V) ∧
    q * normalizedEntropy (localizedDensity (weight L) D q) (tensorDensity g) =
      q * absoluteEntropy (localizedDensity (weight L) D q) -
        (∫ V, logTensor g V * branch L D V) / N := by
  let Q := localizedDensity (weight L) D q
  have hr : Integrable (entropyDensity Q (tensorDensity g)) :=
    integrable_entropyDensity_localized hq (weight_measurable _)
      (ae_of_all _ (weight_range _)) hi hp.pos hp.integrable
  have he : (fun V => logTensor g V * branch L D V) =ᵐ[volume]
      fun V => q * (Q V * log (Q V) - entropyDensity Q (tensorDensity g) V) := by
    filter_upwards [hp.pos] with V hV
    have hqv : branch L D V = q * Q V := (mul_div_cancel₀ _ hq.ne').symm
    rw [hqv, entropyDensity, logTensor]
    by_cases hz : Q V = 0
    · simp [hz]
    rw [log_div hz hV.ne']
    ring
  refine ⟨((ha.sub hr).const_mul q).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_const_mul, integral_sub ha hr]
  unfold normalizedEntropy absoluteEntropy Q
  ring

end ShortTail

open ShortTail

/-- The factor of the particle count in the logarithmic error cancels
against the normalization of relative entropy per particle. -/
theorem high_energy_entropy_of_pairing (hn : 0 < N) (hi : InitialDensity a (u 0))
    (h : IsClassicalLandauSolution u σ)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hb : LocallyBoundedLandau u) (hF : IsWeakKacSolution F)
    (h₀ : F 0 = tensorDensity (u 0)) (_hB : 0 < B) (ht : 0 ≤ t)
    (hstep : (∫ V, logTensor (u 0) V * ShortTail.branch a.L₀ (F 0) V) ≤
      (∫ V, logTensor (u t) V * ShortTail.branch a.L₀ (F t) V) + B * N * exp (-2 * (N:ℝ))) :
    discarded a.L₀ (u 0) N * normalizedEntropy
      (localizedDensity (ShortTail.weight a.L₀) (F t) (discarded a.L₀ (u 0) N))
      (tensorDensity (u t)) ≤ (B + 2) * exp (-2 * (N:ℝ)) := by
  have hd := high_contraction hn hi hF h₀
  have hq := discarded_pos hn hi
  have split (s : ℝ) (hs' : 0 ≤ s) := (entropy_split hq (hF.integrable hs')
    (entropy_pair_of_product hn hi h hs hb hF h₀ s hs') (hd.integrable s hs')).2
  have ha := hd.antitone (mem_Ici.mpr (le_refl 0)) (mem_Ici.mpr ht) ht
  have hinit := split 0 le_rfl
  have hbound : discarded a.L₀ (u 0) N * normalizedEntropy
      (localizedDensity (ShortTail.weight a.L₀) (F 0) (discarded a.L₀ (u 0) N))
      (tensorDensity (u 0)) ≤ 2 * exp (-2 * (N:ℝ)) := by
    rw [h₀]
    exact initial_entropy hn hi
  have he := div_le_div_of_nonneg_right hstep (Nat.cast_nonneg N : (0:ℝ) ≤ N)
  rw [add_div, mul_right_comm B, mul_div_cancel_right₀ _ (by positivity : (N:ℝ) ≠ 0)] at he
  rw [split t ht]
  linarith only [hbound, hinit, he, mul_le_mul_of_nonneg_left ha hq.le]

end FengWangKac
