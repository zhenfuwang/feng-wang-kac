import FengWangKac.ParticleEntropyLimitCutoff

/-!
# Mass from compact radial tests

An expanding sequence of smooth energy multipliers converges to one on
configuration space. Since the two densities are integrable, dominated
convergence passes the radial test identities to their signed masses.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff

namespace FengWangKac

open ParticleEntropyLimit

/-- Equality against all smooth compactly supported energy tests determines
the total mass, even for signed integrable densities. -/
theorem integral_eq_of_compact_energy {N : ℕ} {f g : Configuration N → ℝ}
    (hf : Integrable f) (hg : Integrable g)
    (he : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ V, ψ (energy V) * f V) = ∫ V, ψ (energy V) * g V) :
    (∫ V, f V) = ∫ V, g V := by
  let ψ := fun _ : ℝ => (1 : ℝ)
  have hc : ContDiff ℝ ∞ ψ := contDiff_const
  have hb (x : ℝ) (_hx : 0 ≤ x) : ψ x ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have h := (integral_limit hc hb hf).congr fun n => he _ (smooth hc n) (compact ψ n)
  simpa only [ψ,one_mul] using tendsto_nhds_unique h (integral_limit hc hb hg)

end FengWangKac
