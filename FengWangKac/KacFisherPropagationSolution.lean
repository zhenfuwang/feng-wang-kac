import FengWangKac.KacFisherPropagationFisherLimit
import FengWangKac.KacBoundedUniqueness
import FengWangKac.KacProductComparison

/-!
# Fisher propagation for the particle equation

We construct a weak solution with Gaussian comparison and the sharp
per-particle Fisher bound. Uniqueness among energy-locally bounded
solutions identifies the same estimate for any trajectory in that
class. Alternatively, uniqueness at just the initial datum suffices.
-/

noncomputable section
open MeasureTheory Real Filter Set

namespace FengWangKac

open KacFisherPropagation

variable {N : ℕ} {a : InitialBounds} {f : Velocity → ℝ} {F : ℝ → Configuration N → ℝ}

/-- Every orbit from the product datum has a simultaneous weak limit
along the prescribed refinement ultrafilter, with Gaussian comparison. -/
theorem KacFisherPropagation.Orbit.solution {P : Level → ℕ → Configuration N → ℝ}
    (p : Orbit (tensorDensity f) P) (hn : 0 < N) (hf : InitialDensity a f) :
    ∃ G : ℝ → Configuration N → ℝ, IsWeakKacSolution G ∧
      G 0 =ᵐ[volume] tensorDensity f ∧ KacEnvelope G ∧ Endpoint P G := by
  letI : NeZero N := ⟨hn.ne'⟩
  obtain ⟨W,R,w⟩ := window_exists N hf
  obtain ⟨G,hG,h₀,e,hb⟩ := w.weak_limit p (tensor_one hf).continuous (tensorDensity_mass_one hf.mass)
  obtain ⟨C,hC,c,hc,D,hD,d,hd,he⟩ := w.gaussian
  refine ⟨G,hG,h₀,⟨C,hC,c,hc,D,hD,d,hd,?_⟩,e⟩
  intro t _
  filter_upwards [hb t] with V h
  constructor <;> linarith only [(he V).1,(he V).2,(abs_le.mp h).1,(abs_le.mp h).2]

/-- The one-particle Fisher information never exceeds its initial value. -/
theorem InitialDensity.exists_bounded_kac_fisher (hf : InitialDensity a f) (hn : 0 < N) :
    ∃ G : ℝ → Configuration N → ℝ, IsWeakKacSolution G ∧
      G 0 =ᵐ[volume] tensorDensity f ∧ KacEnvelope G ∧
      ∀ t, 0 ≤ t → ParticleFisherBound (G t) (√a.I₀) := by
  letI : NeZero N := ⟨hn.ne'⟩
  obtain ⟨P,p⟩ := orbit_exists hn hf
  obtain ⟨G,hG,h₀,hb,e⟩ := p.solution hn hf
  exact ⟨G,hG,h₀,hb,e.fisher p hf⟩

theorem EnergyLocallyBounded.particleFisherBound (bF : EnergyLocallyBounded F)
    (hn : 0 < N) (hF : IsWeakKacSolution F) (hf : InitialDensity a f)
    (hi : F 0 =ᵐ[volume] tensorDensity f) :
    ∀ t, 0 ≤ t → ParticleFisherBound (F t) (√a.I₀) := by
  letI : NeZero N := ⟨hn.ne'⟩
  obtain ⟨P,p⟩ := orbit_exists hn hf
  obtain ⟨G,hG,h₀,hb,e⟩ := p.solution hn hf
  have eq := bF.unique hb.energy_bounded hn hF hG (hi.trans h₀.symm)
  exact (e.congr (fun t ht => (eq t ht).symm)).fisher p hf

theorem UniqueWeakKacFrom.particleFisherBound (hw : UniqueWeakKacFrom F)
    (hn : 0 < N) (hf : InitialDensity a f) (hi : F 0 =ᵐ[volume] tensorDensity f) :
    ∀ t, 0 ≤ t → ParticleFisherBound (F t) (√a.I₀) := by
  letI : NeZero N := ⟨hn.ne'⟩
  obtain ⟨P,p⟩ := orbit_exists hn hf
  obtain ⟨G,hG,h₀,_,e⟩ := p.solution hn hf
  have eq := hw hG (hi.trans h₀.symm)
  exact (e.congr (fun t ht => (eq t ht).symm)).fisher p hf

theorem EnergyLocallyBounded.uniformParticleFisher (bF : EnergyLocallyBounded F)
    (hn : 0 < N) (hF : IsWeakKacSolution F) (hf : InitialDensity a f)
    (hi : F 0 =ᵐ[volume] tensorDensity f) : UniformParticleFisher F := by
  refine ⟨√a.I₀,sqrt_nonneg _,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact bF.particleFisherBound hn hF hf hi t (le_of_lt ht)

theorem UniqueWeakKacFrom.uniformParticleFisher (hw : UniqueWeakKacFrom F)
    (hn : 0 < N) (hf : InitialDensity a f) (hi : F 0 =ᵐ[volume] tensorDensity f) :
    UniformParticleFisher F := by
  refine ⟨√a.I₀,sqrt_nonneg _,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact hw.particleFisherBound hn hf hi t (le_of_lt ht)

end FengWangKac
