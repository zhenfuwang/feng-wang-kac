import FengWangKac.BoltzmannCutoffReference

/-! # Collision operators and time equations under a.e. changes of representative -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B : ℝ → ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {X Y : ℝ → State n} {C' a' : ℝ}
variable {g : Velocity → ℝ} {d m l r δ q : ℝ}
variable {E c₀ C₀ a₀ A₀ c₁ A₁ : ℝ}
variable {u' : ℝ → Velocity → ℝ}

theorem product_ae (h : f =ᵐ[volume] g) :
    product f f =ᵐ[volume] product g g := by
  have h₁ : ∀ᵐ p : Pair ∂volume, f p.1 = g p.1 := Measure.quasiMeasurePreserving_fst.ae h
  have h₂ : ∀ᵐ p : Pair ∂volume, f p.2 = g p.2 := Measure.quasiMeasurePreserving_snd.ae h
  filter_upwards [h₁,h₂] with p ha hb
  rw [product,product,ha,hb]

theorem Q_congr (W : Rate) (h : f =ᵐ[volume] g) :
    Q W f f =ᵐ[volume] Q W g g := by
  have h₁ : ∀ᵐ z ∂events, product f f z.1 = product g g z.1 :=
    Measure.quasiMeasurePreserving_fst.ae (product_ae h)
  have h₂ := reversal_preserving.quasiMeasurePreserving.ae h₁
  have hp : W.pair.generator (product f f) =ᵐ[volume] W.pair.generator (product g g) := by
    filter_upwards [Measure.ae_ae_of_ae_prod h₁,Measure.ae_ae_of_ae_prod h₂] with p ha hb
    apply integral_congr_ae
    filter_upwards [ha,hb] with σ hx hy
    change product f f (reverse (p,σ)).1 = product g g (reverse (p,σ)).1 at hy
    rw [reverse_left] at hy
    simp only [Jump.move,Rate.pair_target,after,hx,hy]
  filter_upwards [Measure.ae_ae_of_ae_prod hp] with v hv
  exact integral_congr_ae hv

theorem SolvesCutoff.congr (hq : SolvesCutoff W u T)
    (hu : Measurable (Function.uncurry u)) (hu' : Measurable (Function.uncurry u'))
    (h : ∀ᵐ v ∂volume, ∀ t ∈ Icc 0 T, u t v = u' t v) :
    SolvesCutoff W u' T := by
  have hh : MeasurableSet {p : ℝ × Velocity | p.1 ∈ Icc 0 T →
      Q W (u p.1) (u p.1) p.2 = Q W (u' p.1) (u' p.1) p.2} := by
    simp only [imp_iff_not_or,setOf_or]
    exact (measurable_fst measurableSet_Icc).compl.union
      (measurableSet_eq_fun (measurable_Q W hu) (measurable_Q W hu'))
  have hp : ∀ᵐ v ∂volume, ∀ᵐ t ∂volume, t ∈ Icc 0 T →
      Q W (u t) (u t) v = Q W (u' t) (u' t) v := by
    apply (Measure.ae_ae_comm hh).mp
    filter_upwards with t
    by_cases ht : t ∈ Icc 0 T
    · have he : u t =ᵐ[volume] u' t := h.mono fun _ hv => hv t ht
      exact (Q_congr W he).mono fun _ hz _ => hz
    exact ae_of_all _ fun _ ht' => (ht ht').elim
  filter_upwards [hq,h,hp] with v he hv hi t ht
  rw [← hv t ht,← hv 0 ⟨le_rfl,ht.1.trans ht.2⟩,he t ht]
  congr 1
  apply intervalIntegral.integral_congr_ae
  rw [uIoc_of_le ht.1]
  filter_upwards [hi] with r hr hs
  exact hr ⟨hs.1.le,hs.2.trans ht.2⟩

end FengWangKac.Boltzmann
