import FengWangKac.BoltzmannSquareTubeCost

/-! # Divergent time integral of the packet lower bounds -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.PacketsTest
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity Partial Partial.Smoothing
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Appendix Relaxation
open Packets Matching
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {Z₀ : ℝ → ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}

theorem lower_integral (d : ℝ) (hr : 0 < R) :
    IntegrableOn (fun t => d*R^3/t) (costInterval R) ∧
      (∫ t in costInterval R, d*R^3/t) = 8*d*R^5 := by
  have he : d/R^3*R^6 = d*R^3 := by field_simp
  have hi := Packets.cost_integrable (d/R^3) R
  have hh := Packets.cost_integral (d/R^3) R
  rw [he] at hi hh
  exact ⟨hi,hh.trans (by field_simp)⟩

theorem lower_on (hr : 0 < R) (ht : costInterval R ⊆ Ioc 0 T)
    (hZ : IntegrableOn Z₀ (Ioc 0 T)) (he : ∀ᵐ t ∂volume.restrict (Ioc 0 T), 0 < Z₀ t)
    (h : ∀ᵐ t ∂volume.restrict (costInterval R), d*R^3/t ≤ Z₀ t) :
    8*d*R^5 ≤ ∫ t in Ioc 0 T, Z₀ t := by
  obtain ⟨hi,hh⟩ := lower_integral d hr
  rw [← hh]
  exact (integral_mono_ae hi (hZ.mono_set ht) h).trans
    (setIntegral_mono_set hZ (he.mono fun _ ha => ha.le) (Eventually.of_forall ht))

theorem impossible (hT : 0 < T) (he : Envelope W u T Z₀) (hd : 0 < d)
    (hh : ∀ᶠ j in atTop, ∀ t ∈ Packets.window (Packets.scale j), ∀ U > (0:ℝ),
      SquareAt W (u t) U → d*(Packets.scale j)^3/t ≤ U) : False := by
  have htop : Tendsto (fun j => 8*d*(Packets.scale j)^5) atTop atTop :=
    ((tendsto_pow_atTop (by decide : 5 ≠ 0)).comp scale_top).const_mul_atTop (by positivity)
  obtain ⟨j,hj,ht,hg⟩ := (hh.and ((scale_top.eventually (time_contained hT)).and
    (htop.eventually (eventually_gt_atTop (∫ t in Ioc 0 T, Z₀ t))))).exists
  have hs : costInterval (Packets.scale j) ⊆ Ioc 0 T :=
    fun t h => ⟨(time_bounds (cost_subset _ h)).1,(ht t (cost_subset _ h)).2⟩
  refine hg.not_ge (lower_on (scale_pos j) hs he.integrable he.positive ?_)
  have hz := ae_mono (Measure.restrict_mono hs le_rfl) (he.positive.and he.square)
  filter_upwards [hz,ae_restrict_mem measurableSet_Icc] with t ht' ht''
  exact hj t (cost_subset _ ht'') (Z₀ t) ht'.1 ht'.2

end Continuation.Fluctuation.PacketsTest
end FengWangKac.Boltzmann
