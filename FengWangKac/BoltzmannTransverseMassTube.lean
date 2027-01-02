import FengWangKac.BoltzmannTransverseMassAngle

/-! # A ball bound controls tubes about every line through the center -/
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

structure Distribution (g : Velocity → ℝ) (x : Velocity) (D B j ρ : ℝ) : Prop where
  range : 1 ≤ D
  bound : 0 < B
  power : 2 < j
  measurable : Measurable g
  nonneg : ∀ w, 0 ≤ g w
  mass : Expected volume g 1
  support : ∀ w, 0 < g w → ‖x-w‖ ≤ D
  balls : ∀ t > (0:ℝ), ρ ≤ t → ∀ y, (∫ w in closedBall y t, g w) ≤ B*t^j

def tube (x : Velocity) (e : Direction) (r : ℝ) :=
  {w : Velocity | ‖side e (x-w)‖ ≤ r}

theorem tube_meas (x : Velocity) (e : Direction) (r : ℝ) : MeasurableSet (tube x e r) :=
  measurableSet_le (Continuous.measurable (by unfold side; fun_prop)) measurable_const

theorem segment (hD : 1 ≤ D) (hr : r ∈ Ioc (0:ℝ) 1)
    (hd : ‖x-w‖ ≤ D) (ht : w ∈ tube x e r) :
    ∃ s : ℝ, Icc s (s+r) ⊆ Icc (-2*D) (2*D) ∧
      ∀ t ∈ Icc s (s+r), w ∈ closedBall (x-t • (e:Velocity)) (2*r) := by
  let s := ⟪(e:Velocity),x-w⟫_ℝ
  have hs : |s| ≤ D := (abs_real_inner_le_norm _ _).trans (by rw [unit_norm,one_mul]; exact hd)
  have hl := abs_le.mp hs
  refine ⟨s,Icc_subset_Icc (by linarith [hl.1]) (by linarith [hl.2,hr.2]),?_⟩
  intro t h
  rw [mem_closedBall,dist_comm,dist_eq_norm,
    show x - t • (e:Velocity) - w = side e (x-w) - (t-s) • (e:Velocity) by
      unfold side s; rw [sub_smul]; abel]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,unit_norm,mul_one,Real.norm_of_nonneg (sub_nonneg.mpr h.1)]
  change ‖side e (x-w)‖ ≤ r at ht
  linarith only [ht,h.2]

def sampleLine (x : Velocity) (e : Direction) (r : ℝ) (g : Velocity → ℝ)
    (t : ℝ) := (closedBall (x-t • (e:Velocity)) (2*r)).indicator g

theorem Distribution.line_integrable (h : Distribution g x D B j ρ) (e : Direction) (r : ℝ) :
    Integrable (Function.uncurry (sampleLine x e r g))
      ((volume.restrict (Icc (-2*D) (2*D))).prod volume) := by
  have hm : Measurable (Function.uncurry (sampleLine x e r g)) := by
    change Measurable (fun p : ℝ × Velocity =>
      (closedBall (x-p.1 • (e:Velocity)) (2*r)).indicator g p.2)
    simp only [indicator,mem_closedBall]
    exact Measurable.ite (measurableSet_le (measurable_snd.dist
      (measurable_const.sub (measurable_fst.smul measurable_const))) measurable_const)
      (h.measurable.comp measurable_snd) measurable_const
  have hi : Integrable (fun _ => (1:ℝ)) (volume.restrict (Icc (-2*D) (2*D))) :=
    integrableOn_const measure_Icc_lt_top.ne
  refine (hi.mul_prod h.mass.integrable).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  change ‖(closedBall _ _).indicator g p.2‖ ≤ 1 * g p.2
  rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ => h.nonneg _) _),one_mul]
  exact indicator_le_self' (fun _ _ => h.nonneg _) _

end LocalMass.Transverse
end FengWangKac.Boltzmann.Continuation.Viscosity
