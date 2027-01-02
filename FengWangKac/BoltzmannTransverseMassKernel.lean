import FengWangKac.BoltzmannTransverseMassSum

/-! # The averaged incidence function of velocity strips -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Transverse
open Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}
variable {Ω Ω' : Set Velocity} {u₁ u₂ e₁' e₂' : Velocity} {a₂ b₂ c₂ h₃ : ℝ}
variable {G₁ G₂ G₃ : ℝ} {μ : Measure Velocity}

def incidence (x : Velocity) (R a : ℝ) (w : Velocity) :=
  (strip (incoming (x,w):Velocity) R a).indicator (fun _ => (1:ℝ))

def average (g : Velocity → ℝ) (x : Velocity) (R a : ℝ) (z : Velocity) :=
  ∫ w, g w * incidence x R a w z

theorem inc_meas (x : Velocity) (R a : ℝ) : Measurable (Function.uncurry (incidence x R a)) := by
  have h : Measurable (fun p : Velocity × Velocity => (incoming (x,p.1):Velocity)) :=
    measurable_subtype_coe.comp (measurable_incoming.comp (measurable_const.prodMk measurable_fst))
  change Measurable (fun p : Velocity × Velocity =>
    (strip (incoming (x,p.1):Velocity) R a).indicator (fun _ => (1:ℝ)) p.2)
  simp only [strip,indicator,mem_inter_iff,mem_setOf_eq]
  have h' : Measurable (fun p : Velocity × Velocity => ⟪(incoming (x,p.1):Velocity),p.2⟫_ℝ) :=
    continuous_inner.measurable.comp (h.prodMk measurable_snd)
  exact Measurable.ite ((measurable_snd measurableSet_closedBall).inter
    (measurableSet_le h'.abs measurable_const)) measurable_const measurable_const

theorem inc_mem (x : Velocity) (R a : ℝ) (w z : Velocity) :
    incidence x R a w z ∈ Icc (0:ℝ) 1 :=
  ⟨indicator_nonneg (fun _ _ => zero_le_one) _,indicator_le_self' (fun _ _ => zero_le_one) _⟩

theorem inc_int (x : Velocity) (R a : ℝ) (w : Velocity) :
    Integrable (incidence x R a w) :=
  (integrableOn_const (measure_ne_top_of_subset inter_subset_left measure_closedBall_lt_top.ne)
    ).integrable_indicator (strip_meas _ _ _)

theorem average_meas (hg : Measurable g) (x : Velocity) (R a : ℝ) :
    Measurable (average g x R a) := by
  have h := (inc_meas x R a).comp measurable_swap
  simp only [Function.comp_def,Prod.swap,Function.uncurry] at h
  have hm : Measurable (fun p : Velocity × Velocity => g p.2 * incidence x R a p.2 p.1) :=
    (hg.comp measurable_snd).mul h
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- A nonnegative subdensity of collision partners viewed from a center.
No ball estimates or support restrictions enter the incidence identities. -/
structure Source (g : Velocity → ℝ) (x : Velocity) : Prop where
  measurable : Measurable g
  nonneg : ∀ w, 0 ≤ g w
  mass : Expected volume g 1

theorem Distribution.source (h : Distribution g x D B j ρ) : Source g x :=
  ⟨h.measurable,h.nonneg,h.mass⟩

theorem Source.mem (h : Source g x) (R a : ℝ) (z : Velocity) :
    average g x R a z ∈ Icc (0:ℝ) 1 := by
  have hz := (inc_meas x R a).comp
    (show Measurable (fun w : Velocity => (w,z)) from measurable_id.prodMk measurable_const)
  simp only [Function.comp_def,Function.uncurry] at hz
  exact ⟨integral_nonneg (fun _ => mul_nonneg (h.nonneg _) (inc_mem _ _ _ _ _).1),
    (h.mass.mono (h.measurable.mul hz)
      (fun _ => mul_nonneg (h.nonneg _) (inc_mem _ _ _ _ _).1)
      (fun _ => mul_le_of_le_one_right (h.nonneg _) (inc_mem _ _ _ _ _).2)).le⟩

theorem Source.integrable (h : Source g x) (R a : ℝ) :
    Integrable (average g x R a) := by
  have hi : Integrable ((closedBall (0:Velocity) R).indicator (fun _ => (1:ℝ))) :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall
  refine hi.mono' (average_meas h.measurable x R a).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (h.mem R a z).1]
  by_cases hz : z ∈ closedBall (0:Velocity) R
  · rw [indicator_of_mem hz]
    exact (h.mem R a z).2
  simp [average,incidence,strip,hz]

theorem Distribution.mem (h : Distribution g x D B j ρ) (R a : ℝ) (z : Velocity) :
    average g x R a z ∈ Icc (0:ℝ) 1 :=
  h.source.mem R a z

theorem Distribution.integrable (h : Distribution g x D B j ρ) (R a : ℝ) :
    Integrable (average g x R a) :=
  h.source.integrable R a

end LocalMass.Transverse
end FengWangKac.Boltzmann.Continuation.Viscosity
