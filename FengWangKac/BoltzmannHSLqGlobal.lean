import FengWangKac.BoltzmannHSLqTime

/-! # Global weak solutions with physical Fisher control and dissipation -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory LongTime Appendix
open Sharp.Sobolev

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {q : ℝ → Velocity → ℝ} {γ' : ℝ}
variable {G J H : Velocity → Velocity} {Gs : ℕ → Velocity → Velocity}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {μ' : Measure Ω'}
variable {V W : Ω → Velocity} {Vs Ws : ℕ → Ω → Velocity}
variable {𝒰 : Ultrafilter ℕ}

variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}



/-- Global conservative, dissipative weak solutions with two distributional
gradient identities at each time, a locally uniform lower Gaussian and
a global bound for the physical center dissipation. -/
structure FisherSolution (b : Angular) (γ : ℝ) (f : Velocity → ℝ)
    (u : ℝ → Velocity → ℝ) : Prop extends DissipativeSolution b γ f u where
  floor : ∀ T ≥ (0:ℝ), ∃ c > (0:ℝ), ∃ A > (0:ℝ),
    ∀ t ∈ Icc 0 T, ∀ᵐ v ∂volume, bell c A v ≤ u t v
  sobolev : ∀ t ≥ 0, SobolevSlice (u t) (canonical (u t))
  integrated : ∀ t ≥ 0, 2 * squareIntegral volume (canonical (u t)) +
      (∫⁻ r in Ioc 0 t, center b γ (u r) (canonical (u r))) ≤
        2 * ENNReal.ofReal (Fisher.information f)

theorem Scheme.Limit.fisher_solution {S : Scheme b γ f} (h : S.Limit φ u) :
    FisherSolution b γ f u := by
  refine ⟨h.dissipative,?_,fun _ => h.canonical_slice,fun _ => h.integrated⟩
  intro T hT
  obtain ⟨c,hc,A,hA,hb⟩ := Partial.scheme_floor S hT
  refine ⟨c,hc,A,hA,fun t ht => ?_⟩
  filter_upwards [h.pointwise t ht.1] with v hv
  exact ge_of_tendsto' hv fun n => hb (φ n) t ht v

namespace FisherSolution

variable (h : FisherSolution b γ f u)
include h

theorem information (ht : 0 ≤ t) :
    (∫ v, ‖canonical (u t) v‖^2) ≤ Fisher.information f := by
  have hp : 0 ≤ Fisher.information f := mul_nonneg (by norm_num)
    (integral_nonneg fun _ => sq_nonneg _)
  have hi := le_trans (self_le_add_right _ _) (h.integrated t ht)
  rw [ENNReal.mul_le_mul_left (by norm_num) (by norm_num),
    squareIntegral_eq (h.sobolev t ht).mem,ENNReal.ofReal_le_ofReal_iff hp] at hi
  exact hi

theorem global_dissipation :
    (∫⁻ r in Ioi 0, center b γ (u r) (canonical (u r))) ≤
      2 * ENNReal.ofReal (Fisher.information f) :=
  infinite_time (center_meas b γ h.joint) fun t ht => le_add_self.trans (h.integrated t ht)

theorem center_integrable :
    IntegrableOn (fun r => (center b γ (u r) (canonical (u r))).toReal) (Ioi 0) :=
  integrable_toReal_of_lintegral_ne_top (center_meas b γ h.joint).aemeasurable
    (h.global_dissipation.trans_lt (by finiteness)).ne

theorem center_finite :
    ∀ᵐ r ∂volume.restrict (Ioi 0), center b γ (u r) (canonical (u r)) < ⊤ :=
  ae_lt_top (center_meas b γ h.joint)
    (h.global_dissipation.trans_lt (by finiteness)).ne

end FisherSolution

theorem global_fisher (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hc : γ + ν₀ ≤ -2) :
    ∃ u, FisherSolution b γ f u ∧ Relaxes u (equilibriumDensity f) := by
  obtain ⟨S⟩ := scheme_exists hf hb hγ hg hd hc
  obtain ⟨φ,u,h⟩ := S.limit_exists
  exact ⟨u,h.fisher_solution,h.relaxes hb⟩

end Continuation.Viscosity
end FengWangKac.Boltzmann
