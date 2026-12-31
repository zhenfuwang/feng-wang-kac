import FengWangKac.BoltzmannHSLweDeriv

/-! # Variation identities for all displacement directions -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ParticleFI

open MeasureTheory
open scoped ContDiff ENNReal

variable {n : ℕ} {i j : Fin n} {V W : Configuration n} {p : Pair} {σ e d : Direction}
variable {F G H : Configuration n → ℝ} {x y z : State n} {C : Set (State n)}
variable {b : Angular} {γ ε δ Λ c h s t a r M K L : ℝ}

variable {τ u ν₀ l D : ℝ} {β : ℝ → ℝ}
variable {f g q : C(Direction, ℝ)} {R : Orthogonal}

variable {P : ℝ → SphereOperator} {ξ η v w u₀ : Velocity}
variable {A : Velocity →L[ℝ] Velocity} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

open Fisher
variable {x₀ y₀ u₁ u₂ : SphereFunction} {α : ℝ} {z₀ : Directions}

variable {Ψ : Velocity → ℝ} {X₀ Y₀ : Fin 3 → SphereFunction}

variable {B : Configuration n} {ρ : ℝ} {k : Fin 3}

variable {Y : Displacement n}

structure Related (b : Angular) (h γ : ℝ) (i j : Fin n)
    (F G : Configuration n → ℝ) : Prop where
  left : ContDiff ℝ 2 F
  right : ContDiff ℝ 2 G
  shell : ∀ (V : Configuration n) (u : Velocity) (r : ℝ), 0 < r →
    fullStep b (h*r^γ) (sectionOf i j left.continuous V u r) =
      sectionOf i j right.continuous V u r

theorem related_response (hb : First b) (hh : 0 < h) (γ : ℝ) (hij : i ≠ j)
    (hf : ContDiff ℝ 2 F) (ha : Away i j F) :
    Related b h γ i j F (response (fullStep b) h γ i j hf.continuous) :=
  ⟨hf,response_smooth (full_resolvent hb) hh γ hij hf ha,
    fun V u _ hr => (section_response _ _ _ hij hf.continuous _ V u hr).symm⟩

theorem Related.moving (H : Related b h γ i j F G) (hb : First b) (hh : 0 < h)
    (V : Configuration n) (u : Velocity) (hr : 0 < r) (Y : Displacement n) :
    ∀ᶠ s in 𝓝 (0:ℝ), fullStep b (h*(r+s*Y.2.2.1)^γ)
      (sample i j H.left.continuous (motion V u r Y s)) =
      sample i j H.right.continuous (motion V u r Y s) := by
  have ht : Tendsto (fun s => r+s*Y.2.2.1) (𝓝 (0:ℝ)) (𝓝 r) := by
    simpa using (tendsto_const_nhds (x := r) (f := 𝓝 (0:ℝ))).add
      (tendsto_id.mul_const Y.2.2.1)
  filter_upwards [ht.eventually (lt_mem_nhds hr)] with s hs
  have hp : 0 < r+s*Y.2.2.1 := hs
  unfold motion
  rw [sample_rotate,sample_rotate,(full_resolvent hb).covariant
    (mul_pos hh (Real.rpow_pos_of_pos hp γ)),H.shell _ _ _ hp]

theorem frequency_derivative (hh : 0 < h) (hr : 0 < r) (γ ρ : ℝ) :
    HasDerivAt (fun s => h * (r+s*ρ)^γ) ((ρ*(γ/r)) * (h*r^γ)) 0 := by
  have hd : HasDerivAt (fun s => r+s*ρ) ρ 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const ρ).const_add r
  have hn : (fun s => r+s*ρ) 0 ≠ 0 := by simpa using hr.ne'
  have hd' := (hd.rpow_const (p := γ) (Or.inl hn)).const_mul h
  simp only [zero_mul,add_zero,Real.rpow_sub_one hr.ne'] at hd'
  convert hd' using 1
  field_simp

def shiftedSection (i j : Fin n) (hf : ContDiff ℝ 2 F) (a : ℝ) (V : Configuration n)
    (u : Velocity) (r : ℝ) : SphereFunction :=
  ContinuousMap.const _ a + sectionOf i j hf.continuous V u r

theorem Related.varies (H : Related b h γ i j F G) (hb : First b) (hh : 0 < h)
    (V : Configuration n) (u : Velocity) (hr : 0 < r) (Y : Displacement n) (a : ℝ) :
    Variation b (h*r^γ) (Y.2.2.1*(γ/r))
      (shiftedSection i j H.right a V u r) (vary i j H.right V u r Y)
      (shiftedSection i j H.left a V u r) (vary i j H.left V u r Y) := by
  have hn := mul_pos hh (Real.rpow_pos_of_pos hr γ)
  refine variation_of_step hb hn (section_regular H.right _ _ _ _ _) (section_regular H.left _ _ _ _ _)
    (vary_regular _ _ _ _ _ _ _) (vary_regular _ _ _ _ _ _ _) (H.shell V u r hr) ?_ a
  have hd := (full_resolvent hb).derivative (frequency_derivative hh hr γ Y.2.2.1)
    (by simpa using hn) (sample_derivative H.left i j V u r Y)
      (sample_derivative H.right i j V u r Y) (H.moving hb hh V u hr Y)
  rw [zero_mul,add_zero,mul_div_cancel_right₀ _ hn.ne',motion_zero] at hd
  exact hd.symm

end ParticleFI
end FengWangKac.Boltzmann
