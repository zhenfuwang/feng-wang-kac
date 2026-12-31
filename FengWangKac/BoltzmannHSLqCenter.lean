import FengWangKac.BoltzmannHSLqJump

/-! # The square-root kernel and center Fisher dissipation -/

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



def rootRate (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (x : Event) :=
  √(full b γ x * ((product f f (before x) + product f f (after x))/4))

def center (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (G : Velocity → Velocity) : ℝ≥0∞ :=
  squareIntegral events (rootRate b γ f • jump f G)

theorem Varying.outgoing (h : Varying volume seq f) :
    Varying events (fun n => product (seq n) (seq n) ∘ after) (product f f ∘ after) := by
  have hp : Varying volume (fun n => product (seq n) (seq n)) (product f f) :=
    (h.compose Measure.quasiMeasurePreserving_fst).mul
      (h.compose Measure.quasiMeasurePreserving_snd)
  have he : after = before ∘ reversal := funext fun x => (before_reverse x).symm
  rw [he]
  exact hp.compose (Measure.quasiMeasurePreserving_fst.comp
    reversal_preserving.quasiMeasurePreserving)

theorem Varying.root {laws : ℕ → Angular} {gammas : ℕ → ℝ}
    (h : Varying volume seq f)
    (hK : ∀ x : Event, Tendsto (fun n => full (laws n) (gammas n) x) atTop
      (𝓝 (full b γ x))) :
    Varying events (fun n => rootRate (laws n) (gammas n) (seq n)) (rootRate b γ f) := by
  have hv : Varying events (fun n => ⇑(full (laws n) (gammas n))) (full b γ) :=
    ⟨fun n => (full _ _).measurable,(full _ _).measurable,ae_of_all _ hK⟩
  have hp : Varying volume (fun n => product (seq n) (seq n)) (product f f) :=
    (h.compose Measure.quasiMeasurePreserving_fst).mul
      (h.compose Measure.quasiMeasurePreserving_snd)
  have ht : Varying events (fun n => product (seq n) (seq n) ∘ before) (product f f ∘ before) :=
    hp.compose Measure.quasiMeasurePreserving_fst
  exact (hv.mul ((ht.add h.outgoing).div (Varying.constant 4)
    (ae_of_all _ fun _ => by norm_num))).sqrt

def halfGradient (f : Velocity → ℝ) (v : Velocity) := √(f v) • logGradient f v

theorem score_eq (hf : PositiveDensity f) :
    weakScore f (halfGradient f) = logGradient f := by
  funext v
  exact inv_smul_smul₀ (Real.sqrt_pos_of_pos (hf.pos v)).ne' _

theorem center_square (hf : PositiveDensity f) (b : Angular) (γ : ℝ) (x : Event) :
    ‖(rootRate b γ f • jump f (halfGradient f)) x‖^2 =
      full b γ x * Fisher.Center.cost f x := by
  change ‖rootRate b γ f x • jump f (halfGradient f) x‖^2 = _
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,rootRate,Real.sq_sqrt
    (mul_nonneg ((full b γ).nonneg x)
      (div_nonneg (add_pos (product_pos hf _) (product_pos hf _)).le (by norm_num))),
    mul_assoc,jump,parallelScore,parallelScore,score_eq hf]
  rfl

theorem center_eq (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ) :
    center b γ f (halfGradient f) = ENNReal.ofReal (Fisher.Center.diss b γ f) := by
  have hi := Fisher.Center.cost_integrable hf hb hγ
  have hj : Integrable (fun x => full b γ x * Fisher.Center.cost f x) events :=
    (full b γ).pair.law_integrable.mp hi
  have ht : (∫ x, full b γ x * Fisher.Center.cost f x ∂events) = Fisher.Center.diss b γ f :=
    ((full b γ).pair.law_integral _).symm
  rw [center,squareIntegral,← ht,ofReal_integral_eq_lintegral_ofReal hj
    (ae_of_all _ fun x => mul_nonneg ((full b γ).nonneg _) (Fisher.Center.cost_nonneg hf.density x))]
  simp_rw [center_square hf.density]

end Continuation.Viscosity
end FengWangKac.Boltzmann
