import FengWangKac.BoltzmannHSUmInitial
import FengWangKac.BoltzmannHSLnDistance

/-! # Compactness of the positive exceptional time set and eventual uniform bounds -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
open Fisher.LocalCap

variable {Λ : ℝ}
variable {W : ℝ → ℝ} {paths : ℕ → ℝ → Velocity → ℝ}
variable {H J : ℝ → ℝ} {d₁ d₂ P₀ : ℝ} {E : Set ℝ}
variable {t : ℝ}
variable {fees : ℕ → ℝ → ℝ} {F : Finset ℝ}
open Viscosity

theorem scheme_ceiling (H : Balance γ ν₀ σ k) (hb : PowerAngles b β ν₀ (π/2) l D)
    (S : Viscosity.Scheme b γ f) :
    ∃ M > (0:ℝ), ∃ T > (0:ℝ), ∀ n : ℕ, ∀ t ≥ T, ∀ v, S.path n t v ≤ M :=
  scheme_tail H hb S fun _ hδ => S.uniform_l1 hb hδ

theorem scheme_compact (H : Balance γ ν₀ σ k) (hb : PowerAngles b β ν₀ (π/2) l D)
    (S : Viscosity.Scheme b γ f) (φ : ℕ → ℕ) :
    IsCompact {t | 0 < t ∧ Burst (S.path ∘ φ) t} := by
  obtain ⟨_,_,_,hτ,hi⟩ := scheme_initial hb S
  obtain ⟨_,_,_,_,he⟩ := scheme_ceiling H hb S
  exact compact_burst (fun n => hi (φ n)) (fun n => he (φ n)) hτ

theorem limit_ceiling (H : Balance γ ν₀ σ k) (hb : PowerAngles b β ν₀ (π/2) l D)
    {S : Viscosity.Scheme b γ f} {φ : ℕ → ℕ} (h : S.Limit φ u) :
    ∃ M > (0:ℝ), ∃ T > (0:ℝ), ∀ t ≥ T, ∀ᵐ v, u t v ≤ M := by
  obtain ⟨M,hM,T,hT,he⟩ := scheme_ceiling H hb S
  refine ⟨M,hM,T,hT,fun t ht => ?_⟩
  filter_upwards [h.pointwise t (hT.le.trans ht)] with v hv
  exact le_of_tendsto' hv (fun n => he (φ n) t ht v)

/-- In the intermediate supercritical range the possibly singular times
lie in a compact subset of the positive half-line. The solution is
uniformly bounded on a whole infinite time interval. -/
theorem global_compact (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hc : γ+ν₀ < -2) (he : -2 < γ+2*ν₀) :
    ∃ u, DissipativeSolution b γ f u ∧ Relaxes u (equilibriumDensity f) ∧
      (∃ M > (0:ℝ), ∃ T > (0:ℝ), ∀ t ≥ T, ∀ᵐ v, u t v ≤ M) ∧
      ∃ E : Set ℝ, IsCompact E ∧ E ⊆ Ioi 0 ∧ volume E = 0 ∧
        dimH E ≤ ENNReal.ofReal ((-2-γ-ν₀)/ν₀) ∧
        ∀ t > 0, t ∉ E → LocallyBounded u t := by
  obtain ⟨σ,k,H⟩ := Balance.make hγ hc he
  obtain ⟨S⟩ := scheme_exists hf hb hγ hg hd hc.le
  obtain ⟨φ,u,h⟩ := S.limit_exists
  rw [show -2-γ-ν₀ = σ by linarith [H.sum]]
  exact ⟨u,h.dissipative,h.relaxes hb,limit_ceiling H hb h,
    _,scheme_compact H hb S φ,fun _ hx => hx.1,scheme_null H hb S φ,
    scheme_dimension H hb S φ,fun t ht hn => local_bound h ht (fun h' => hn ⟨ht,h'⟩)⟩

end FengWangKac.Boltzmann.Continuation.Partial
