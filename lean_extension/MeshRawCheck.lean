module
public import MeshRaw

@[expose] public section
namespace XorOpenProblems.PriceTable
set_option maxHeartbeats 10000000
set_option maxRecDepth 24000

private theorem run0 : Guarded 0 8 := guarded 0 8 (by decide +kernel)
private theorem run8 : Guarded 8 8 := guarded 8 8 (by decide +kernel)
private theorem run16 : Guarded 16 8 := guarded 16 8 (by decide +kernel)
private theorem run24 : Guarded 24 8 := guarded 24 8 (by decide +kernel)
private theorem run32 : Guarded 32 8 := guarded 32 8 (by decide +kernel)
private theorem run40 : Guarded 40 8 := guarded 40 8 (by decide +kernel)
private theorem run48 : Guarded 48 8 := guarded 48 8 (by decide +kernel)
private theorem run56 : Guarded 56 8 := guarded 56 8 (by decide +kernel)
private theorem run64 : Guarded 64 8 := guarded 64 8 (by decide +kernel)
private theorem run72 : Guarded 72 8 := guarded 72 8 (by decide +kernel)
private theorem run80 : Guarded 80 8 := guarded 80 8 (by decide +kernel)
private theorem run88 : Guarded 88 8 := guarded 88 8 (by decide +kernel)
private theorem run96 : Guarded 96 8 := guarded 96 8 (by decide +kernel)
private theorem run104 : Guarded 104 8 := guarded 104 8 (by decide +kernel)
private theorem run112 : Guarded 112 8 := guarded 112 8 (by decide +kernel)
private theorem run120 : Guarded 120 8 := guarded 120 8 (by decide +kernel)
private theorem run128 : Guarded 128 8 := guarded 128 8 (by decide +kernel)
private theorem run136 : Guarded 136 8 := guarded 136 8 (by decide +kernel)
private theorem run144 : Guarded 144 8 := guarded 144 8 (by decide +kernel)
private theorem run152 : Guarded 152 8 := guarded 152 8 (by decide +kernel)
private theorem run160 : Guarded 160 8 := guarded 160 8 (by decide +kernel)
private theorem run168 : Guarded 168 8 := guarded 168 8 (by decide +kernel)
private theorem run176 : Guarded 176 8 := guarded 176 8 (by decide +kernel)
private theorem run184 : Guarded 184 8 := guarded 184 8 (by decide +kernel)
private theorem run192 : Guarded 192 8 := guarded 192 8 (by decide +kernel)
private theorem run200 : Guarded 200 8 := guarded 200 8 (by decide +kernel)
private theorem run208 : Guarded 208 8 := guarded 208 8 (by decide +kernel)
private theorem run216 : Guarded 216 8 := guarded 216 8 (by decide +kernel)
private theorem run224 : Guarded 224 8 := guarded 224 8 (by decide +kernel)
private theorem run232 : Guarded 232 8 := guarded 232 8 (by decide +kernel)
private theorem run240 : Guarded 240 8 := guarded 240 8 (by decide +kernel)
private theorem run248 : Guarded 248 8 := guarded 248 8 (by decide +kernel)
private theorem run256 : Guarded 256 8 := guarded 256 8 (by decide +kernel)
private theorem run264 : Guarded 264 8 := guarded 264 8 (by decide +kernel)
private theorem run272 : Guarded 272 8 := guarded 272 8 (by decide +kernel)
private theorem run280 : Guarded 280 8 := guarded 280 8 (by decide +kernel)
private theorem run288 : Guarded 288 8 := guarded 288 8 (by decide +kernel)
private theorem run296 : Guarded 296 8 := guarded 296 8 (by decide +kernel)
private theorem run304 : Guarded 304 8 := guarded 304 8 (by decide +kernel)
private theorem run312 : Guarded 312 8 := guarded 312 8 (by decide +kernel)
private theorem run320 : Guarded 320 8 := guarded 320 8 (by decide +kernel)
private theorem run328 : Guarded 328 8 := guarded 328 8 (by decide +kernel)
private theorem run336 : Guarded 336 8 := guarded 336 8 (by decide +kernel)
private theorem run344 : Guarded 344 8 := guarded 344 8 (by decide +kernel)
private theorem run352 : Guarded 352 8 := guarded 352 8 (by decide +kernel)
private theorem run360 : Guarded 360 8 := guarded 360 8 (by decide +kernel)
private theorem run368 : Guarded 368 8 := guarded 368 8 (by decide +kernel)
private theorem run376 : Guarded 376 8 := guarded 376 8 (by decide +kernel)
private theorem run384 : Guarded 384 8 := guarded 384 8 (by decide +kernel)
private theorem run392 : Guarded 392 8 := guarded 392 8 (by decide +kernel)
private theorem run400 : Guarded 400 1 := guarded 400 1 (by decide +kernel)


theorem bounds_ok : Guarded 0 401 :=
  (guarded_add 0 200 201 (guarded_add 0 96 104 (guarded_add 0 48 48 (guarded_add 0 24 24 (guarded_add 0 8 16 run0 (guarded_add 8 8 8 run8 run16)) (guarded_add 24 8 16 run24 (guarded_add 32 8 8 run32 run40))) (guarded_add 48 24 24 (guarded_add 48 8 16 run48 (guarded_add 56 8 8 run56 run64)) (guarded_add 72 8 16 run72 (guarded_add 80 8 8 run80 run88)))) (guarded_add 96 48 56 (guarded_add 96 24 24 (guarded_add 96 8 16 run96 (guarded_add 104 8 8 run104 run112)) (guarded_add 120 8 16 run120 (guarded_add 128 8 8 run128 run136))) (guarded_add 144 24 32 (guarded_add 144 8 16 run144 (guarded_add 152 8 8 run152 run160)) (guarded_add 168 16 16 (guarded_add 168 8 8 run168 run176) (guarded_add 184 8 8 run184 run192))))) (guarded_add 200 104 97 (guarded_add 200 48 56 (guarded_add 200 24 24 (guarded_add 200 8 16 run200 (guarded_add 208 8 8 run208 run216)) (guarded_add 224 8 16 run224 (guarded_add 232 8 8 run232 run240))) (guarded_add 248 24 32 (guarded_add 248 8 16 run248 (guarded_add 256 8 8 run256 run264)) (guarded_add 272 16 16 (guarded_add 272 8 8 run272 run280) (guarded_add 288 8 8 run288 run296)))) (guarded_add 304 48 49 (guarded_add 304 24 24 (guarded_add 304 8 16 run304 (guarded_add 312 8 8 run312 run320)) (guarded_add 328 8 16 run328 (guarded_add 336 8 8 run336 run344))) (guarded_add 352 24 25 (guarded_add 352 8 16 run352 (guarded_add 360 8 8 run360 run368)) (guarded_add 376 16 9 (guarded_add 376 8 8 run376 run384) (guarded_add 392 8 1 run392 run400))))))

end XorOpenProblems.PriceTable
