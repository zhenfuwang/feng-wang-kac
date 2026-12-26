import FengWangKac.MomentProduction
import FengWangKac.MomentEntropyFactor
import FengWangKac.LandauDerivativeBernsteinBounds

/-!
# Linear growth of moments without a uniform density bound

The compactly supported moment equation is tested with an entropy
integrating factor. Both approximation errors can depend on the
time horizon since they vanish after passing to the full moment.
-/

noncomputable section
open MeasureTheory Real Set

namespace FengWangKac.MomentGrowth

variable {a : InitialBounds} {u : ℝ → Velocity → ℝ}

theorem entropy_interval (n : ℕ) (h : LocalLandauInputs a u) {T : ℝ} (hT : 0 ≤ T) :
    Integrable (fun v => bracket v ^ (n+4) * u T v) ∧
    (∫ v, bracket v ^ (n+4) * u T v) ≤
      exp (entropyTerm n * velocityEntropy (u 0) maxwellian) *
        ((∫ v, bracket v ^ (n+4) * u 0 v) + constantTerm n * T) := by
  obtain ⟨α,hα,A,hA,_,_,hg,_⟩ := h.profile (T+1) (by linarith)
  have hu (s : ℝ) (hs : s ∈ Icc 0 T) (v : Velocity) :
      u s v ≤ A * exp (-α * ‖v‖ ^ 2) :=
    ((hg s hs.1 (hs.2.trans (le_add_of_nonneg_right zero_le_one))).pointwise_bounds
      (h.continuous s hs.1) v).2
  obtain ⟨σ,hσ⟩ := h.classical
  have hn := hσ.nonneg
  refine ⟨integrable_of_upper (n+4) (h.continuous T hT) (hn T hT) hα (hu T ⟨hT,le_rfl⟩),?_⟩
  have hm : 0 ≤ ∫ v, bracket v ^ (n+4) * u T v :=
    integral_nonneg fun v => mul_nonneg (pow_pos (bracket_pos v) _).le (hn T hT v)
  have hh := fun t ht => relative_nonneg (h.positiveDensity t ht) (h.entropy_integrable t ht)
  have hc := entropyTerm_pos n
  rcases hT.eq_or_lt with rfl | hT
  · rw [mul_zero,add_zero]
    exact le_mul_of_one_le_left hm (one_le_exp_iff.mpr (mul_nonneg hc.le (hh 0 le_rfl)))
  obtain ⟨M,hM,happrox⟩ := approximation n hA.le
    (by positivity : 0 ≤ A * exp (α/3) / (α/3)) (by positivity : 0 < 2 * (α/3))
  let G := ∫ v : Velocity, bracket v ^ (n+4) * (A * exp (-α * ‖v‖ ^ 2))
  let E := ∫ v : Velocity, bracket v ^ (n+5) * (A * exp (-α * ‖v‖ ^ 2))
  have hG : 0 ≤ G := integral_nonneg fun v => mul_nonneg (pow_pos (bracket_pos v) _).le
    (mul_pos hA (exp_pos _)).le
  rw [← truncated_zero n u T,← truncated_zero n u 0]
  refine entropy_factor (M := truncated n u) (H := fun t => velocityEntropy (u t) maxwellian)
    (A := constantTerm n) (B := M * G) (C := entropyTerm n) (D := fun t => landauEntropyDissipation (u t)) (E := E) hT
    (constantTerm_pos n).le (mul_nonneg hM hG) hc.le
    (truncated_continuous n hσ hα hu) h.entropy_continuous hh
    (fun t ht => (h.entropy_identity t ht).2)
    (fun t ht => landauEntropyDissipation_nonneg (hn t ht.le))
    (by rw [truncated_zero]; exact hm) ?_
  intro r hr hr' t ht
  have hu' := hu t ⟨ht.1.le,ht.2.le⟩
  have ht' := h.continuous t ht.1.le
  have hp := hn t ht.1.le
  have hw := weight_of_upper ht' hp hA hα hu'
  have hf : Data n A (u t) := by
    refine ⟨ht',hp,?_,h.mass t ht.1.le,h.energy t ht.1.le,integrable_of_upper (n+3) ht' hp hα hu'⟩
    intro v
    exact (hu' v).trans (mul_le_of_le_one_right hA.le (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) (sq_nonneg _))))
  refine ⟨moment_cutoff_error (n := n) (g := u) (t := t) ht' hp hα hu' hr,_,compact_test hσ h.smooth ht.1 hw
    (approx_smooth n r) (approx_compact n hr),?_⟩
  have hd := action_entropy h ht.1 hf (integrable_of_upper (n+4) ht' hp hα hu') (σ t) (hσ.factor t ht.1)
  have hy := production_error (Y := constantTerm n + entropyTerm n *
    (∫ v, bracket v ^ (n+4) * u t v) * landauEntropyDissipation (u t)) hf hα hu' hr hM (σ t) (hσ.factor t ht.1)
    (happrox _ hf hw (σ t) (hσ.factor t ht.1) r hr hr') (by
      have hx : 0 ≤ ∫ v, bracket v ^ (n+4) * u t v :=
        integral_nonneg fun v => mul_nonneg (pow_pos (bracket_pos v) _).le (hp v)
      exact add_nonneg (constantTerm_pos _).le (mul_nonneg (mul_nonneg hc.le hx)
        (landauEntropyDissipation_nonneg hp))) hd
  rw [truncated_zero]
  unfold G
  exact hy.trans_eq (by ring)

end FengWangKac.MomentGrowth
