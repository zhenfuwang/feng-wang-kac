import FengWangKac.Exchangeable

/-!
# The weak master equation under common translations

The same displacement is added to every velocity. Relative velocities
are unchanged, including the diagonal where the Coulomb matrix vanishes.
-/

noncomputable section
open MeasureTheory Finset
open scoped ContDiff

namespace FengWangKac.Sharp
variable {n : ℕ}

def shift (w : Velocity) : Configuration n ≃ᵐ Configuration n :=
  MeasurableEquiv.addRight (fun _ => w)

theorem shift_apply (w : Velocity) (V : Configuration n) (i : Fin n) :
    shift w V i = V i + w := rfl

theorem shift_cancel (w : Velocity) (V : Configuration n) : shift (-w) (shift w V) = V := by
  funext i
  simp [shift_apply]

theorem shift_mp (w : Velocity) : MeasurePreserving (shift (n := n) w) :=
  measurePreserving_add_right volume (fun _ => w)

theorem shift_smooth (w : Velocity) : ContDiff ℝ ∞ (shift (n := n) w) :=
  contDiff_id.add contDiff_const

theorem shift_compact {φ : Configuration n → ℝ} (hc : HasCompactSupport φ)
    (w : Velocity) : HasCompactSupport (φ ∘ shift w) := by
  have hk : IsCompact (tsupport φ) := hc
  refine HasCompactSupport.of_support_subset_isCompact
    (hk.image (shift_smooth (-w)).continuous) ?_
  intro V hV
  exact ⟨shift w V, subset_tsupport φ hV, shift_cancel w V⟩

theorem gradient_shift (φ : Configuration n → ℝ) (w : Velocity) (i : Fin n)
    (V : Configuration n) :
    particleGradient (φ ∘ shift w) i V = particleGradient φ i (shift w V) := by
  have hu (v : Velocity) :
      shift w (Function.update V i v) = Function.update (shift w V) i (v+w) := by
    funext j
    by_cases h : j = i
    · subst j
      simp [shift_apply]
    · simp [shift_apply,Function.update_of_ne h]
  simp only [particleGradient, Function.comp_apply, hu,gradient]
  rw [fderiv_comp_add_right (f := fun v => φ (Function.update (shift w V) i v))]
  rfl

theorem divergence_shift (X : Configuration n → Velocity) (w : Velocity)
    (i : Fin n) (V : Configuration n) :
    particleDivergence (X ∘ shift w) i V = particleDivergence X i (shift w V) := by
  refine sum_congr rfl fun k _ => ?_
  exact congrArg (fun v : Velocity => v k) (gradient_shift (fun W => X W k) w i V)

theorem flux_shift (φ : Configuration n → ℝ) (w : Velocity) (i j : Fin n) :
    kacPairFlux (φ ∘ shift w) i j = kacPairFlux φ i j ∘ shift w := by
  funext V
  simp only [Function.comp_apply,kacPairFlux,gradient_shift,shift_apply,add_sub_add_right_eq_sub]

theorem generator_shift (φ : Configuration n → ℝ) (w : Velocity) (V : Configuration n) :
    kacGenerator (φ ∘ shift w) V = kacGenerator φ (shift w V) := by
  simp only [kacGenerator,flux_shift,divergence_shift]

variable {F : ℝ → Configuration n → ℝ}

theorem solution_shift (h : IsWeakKacSolution F) (w : Velocity) :
    IsWeakKacSolution (fun t => F t ∘ shift w) := by
  have hp := shift_mp (n := n) w
  refine ⟨fun t ht => hp.quasiMeasurePreserving.ae (h.nonneg t ht),
    fun t ht => (hp.integral_comp' _).trans (h.mass t ht), ?_⟩
  intro φ hφ hc t ht
  let ψ := φ ∘ shift (-w)
  obtain ⟨hi, hi', he⟩ := h.weak ψ (hφ.comp (shift_smooth (-w)))
    (shift_compact hc (-w)) t ht
  have hg (s : ℝ) : (fun V => kacGenerator φ V * (F s ∘ shift w) V) =
      (fun W => kacGenerator ψ W * F s W) ∘ shift w := by
    funext V
    simp only [Function.comp_apply, ψ, generator_shift, shift_cancel]
  have hg' (s : ℝ) : (∫ V, kacGenerator φ V * (F s ∘ shift w) V) =
      ∫ W, kacGenerator ψ W * F s W := by
    rw [hg]
    exact hp.integral_comp' (fun W => kacGenerator ψ W * F s W)
  have hφ' (s : ℝ) : (∫ V, φ V * (F s ∘ shift w) V) = ∫ W, ψ W * F s W := by
    refine Eq.trans ?_ (hp.integral_comp' (fun W => ψ W * F s W))
    simp only [ψ, Function.comp_apply, shift_cancel]
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hi] with s hs
    rw [hg]
    exact (hp.integrable_comp_emb (shift w).measurableEmbedding).mpr hs
  · simp_rw [hg']
    exact hi'
  · simp_rw [hφ', hg']
    exact he

end FengWangKac.Sharp
